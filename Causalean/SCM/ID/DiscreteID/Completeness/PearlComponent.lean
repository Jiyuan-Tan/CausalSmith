/-
Copyright (c) 2026 Johan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan, Claude
-/

module

public import Causalean.Graph.CComponents
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlLift

/-! # C-components on lifted node sets

Causalean computes c-components by bidirected reachability over observed nodes
(`cComponentOf`). PearlDoCalculus computes them as the closure under latent steps
(`IdAlgo.ccIn`), on vertex sets that contain latents. This file shows that the two agree on
lifted sets (`SWIGGraph.pearlLift`).

**Inside an induced graph.** Let `A` be a set of observed nodes and `C ⊆ A` a set whose
nodes are all bidirected-reachable from one of them, `c₀`, in the graph induced on `A`.
Then the latent closure of the lift of `C` inside the lift of `A` is the lift of the
c-component of `c₀` in the graph induced on `A` (`ccIn_pearlLift`). A latent-step chain
alternates between observed nodes and their latent parents, and two observed nodes one
latent apart are exactly a directly-confounded pair.

**In the whole graph.** The same holds in the whole graph, with PearlDoCalculus's closure
taken inside all vertices (`ccIn_univ_pearlLift`). A latent step always joins an observed
node to one of its latent parents, so the closure never leaves the lift of the observed
nodes, and the graph induced on all observed nodes has the c-components of the original
graph (`induce_observed_bidirectedReachable_iff`).

**Connectivity persists.** If the nodes of `C` are bidirected-reachable from `c₀` in the
graph induced on `C`, they are so in the graph induced on any observed `A ⊇ C`
(`induce_bidirectedReachable_mono`). This is the invariant that the IDENTIFY recursion
keeps for its fixed target set.

## Main results

* `SWIGGraph.mem_induce_unobserved_iff`, `SWIGGraph.induce_bidirectedReachable_mono`
* `SWIGGraph.ccIn_pearlLift`
* `SWIGGraph.induce_observed_bidirectedReachable_iff`, `SWIGGraph.ccIn_univ_pearlLift`
-/

@[expose] public section

namespace Causalean.Graph.SWIGGraph

open Causalean.SCM.ID.Completeness IdAlgo Identification.CFactor

variable {N : Type*} [DecidableEq N] [Fintype N]

/-- For [a single-world intervention graph](hyp:G), [a node set](hyp:T) and [a
node](hyp:u), [the node is unobserved in the graph induced on the set exactly when it is
unobserved in the original graph and has an edge into an observed node of the set](goal). -/
theorem mem_induce_unobserved_iff (G : SWIGGraph N) (T : Finset (SWIGNode N))
    (u : SWIGNode N) :
    u ∈ (G.induce T).unobserved ↔
      u ∈ G.unobserved ∧ ∃ v ∈ T ∩ G.observed, G.dag.edge u v := by
  change u ∈ G.unobserved.filter (fun u => ∃ v ∈ T ∩ G.observed, G.dag.edge u v) ↔ _
  rw [Finset.mem_filter]

/-- For [a standard single-world intervention graph](hyp:G,hG), [a set of observed
nodes](hyp:A,hA), [a subset of it](hyp:C,hCA) and [two nodes](hyp:v,w) such that [the
second is bidirected-reachable from the first in the graph induced on the subset](hyp:h),
[the second is bidirected-reachable from the first in the graph induced on the larger
set](goal). -/
theorem induce_bidirectedReachable_mono (G : SWIGGraph N) (hG : G.isStandard)
    {A C : Finset (SWIGNode N)} (hA : A ⊆ G.observed) (hCA : C ⊆ A) {v w : SWIGNode N}
    (h : (G.induce C).bidirectedReachable v w) : (G.induce A).bidirectedReachable v w := by
  have hC : C ⊆ G.observed := hCA.trans hA
  have hedge : ∀ x y, (G.induce C).dag.edge x y → (G.induce A).dag.edge x y := by
    intro x y e
    obtain ⟨e, hy, hx⟩ := (G.induce_edge_iff hG hC x y).mp e
    exact (G.induce_edge_iff hG hA x y).mpr ⟨e, hCA hy, fun h => hCA (hx h)⟩
  induction h with
  | refl hv =>
    obtain ⟨hvC, hvo⟩ := Finset.mem_inter.mp hv
    exact bidirectedReachable.refl (Finset.mem_inter.mpr ⟨hCA hvC, hvo⟩)
  | step _ hconf ih =>
    obtain ⟨hne, u, hu, e1, e2⟩ := hconf
    obtain ⟨hu, x, hx, ex⟩ := (G.mem_induce_unobserved_iff C u).mp hu
    obtain ⟨hxC, hxo⟩ := Finset.mem_inter.mp hx
    have hu' : u ∈ (G.induce A).unobserved :=
      (G.mem_induce_unobserved_iff A u).mpr
        ⟨hu, x, Finset.mem_inter.mpr ⟨hCA hxC, hxo⟩, ex⟩
    exact bidirectedReachable.step ih ⟨hne, u, hu', hedge _ _ e1, hedge _ _ e2⟩

/-- **Latent closures on lifts.** For [a standard single-world intervention
graph](hyp:G,hG), [a set of observed nodes](hyp:A,hA), [a subset of it](hyp:C,hCA) and [a
node of the subset](hyp:c₀,hc₀) from which [every node of the subset is bidirected-reachable
in the graph induced on the set](hyp:hconn), [the PearlDoCalculus latent closure of the lift
of the subset inside the lift of the set is the lift of the c-component of that node in the
graph induced on the set](goal). -/
theorem ccIn_pearlLift (G : SWIGGraph N) (hG : G.isStandard) {A C : Finset (SWIGNode N)}
    (hA : A ⊆ G.observed) (hCA : C ⊆ A) {c₀ : SWIGNode N} (hc₀ : c₀ ∈ C)
    (hconn : ∀ c ∈ C, (G.induce A).bidirectedReachable c₀ c) :
    ccIn G.toPearlDAG G.pearlLatents (G.pearlLift A) (G.pearlLift C) =
      G.pearlLift ((G.induce A).cComponentOf c₀) := by
  have hc₀A : c₀ ∈ (G.induce A).observed :=
    Finset.mem_inter.mpr ⟨hCA hc₀, hA (hCA hc₀)⟩
  have hK : ∀ v, v ∈ (G.induce A).cComponentOf c₀ ↔ (G.induce A).bidirectedReachable c₀ v :=
    fun v => (G.induce A).mem_cComponentOf_iff_reachable hc₀A
  have hKA : ∀ v, v ∈ (G.induce A).cComponentOf c₀ → v ∈ A := fun v hv =>
    (Finset.mem_inter.mp ((G.induce A).cComponentOf_subset_observed c₀ hv)).1
  have hCK : C ⊆ (G.induce A).cComponentOf c₀ := fun c hc => (hK c).mpr (hconn c hc)
  -- A latent vertex of the translation is an unobserved node of the graph induced on `A`
  -- once it has an edge into `A`.
  have hlatU : ∀ {x y : N}, x ∈ G.pearlLatents → SWIGNode.random y ∈ A →
      G.toPearlDAG.edge x y → SWIGNode.random x ∈ (G.induce A).unobserved := by
    intro x y hx hy e
    exact (G.mem_induce_unobserved_iff A _).mpr
      ⟨G.unobserved_of_edge_of_mem_pearlLatents hG hx e, _,
        Finset.mem_inter.mpr ⟨hy, hA hy⟩, e⟩
  have hlatE : ∀ {x y : N}, x ∈ G.pearlLatents → SWIGNode.random y ∈ A →
      G.toPearlDAG.edge x y →
        (G.induce A).dag.edge (SWIGNode.random x) (SWIGNode.random y) := by
    intro x y hx hy e
    exact (G.induce_edge_iff hG hA _ _).mpr
      ⟨e, hy, fun ho => absurd ho (G.mem_pearlLatents.mp hx)⟩
  -- Every node of the c-component is reached from `c₀` by latent steps inside the lift.
  obtain ⟨c₀', rfl⟩ := G.observed_is_random c₀ (hA (hCA hc₀))
  have hreach : ∀ v, (G.induce A).bidirectedReachable (SWIGNode.random c₀') v →
      ∀ x, v = SWIGNode.random x →
        Relation.ReflTransGen (latInRel G.toPearlDAG G.pearlLatents (G.pearlLift A)) c₀' x := by
    intro v hv
    induction hv with
    | refl _ =>
      intro x hx
      cases hx
      exact Relation.ReflTransGen.refl
    | step _ hconf ih =>
      intro x hx
      subst hx
      obtain ⟨_, u, hu, e1, e2⟩ := hconf
      obtain ⟨e1', hyA, _⟩ := (G.induce_edge_iff hG hA _ _).mp e1
      obtain ⟨e2', hxA, _⟩ := (G.induce_edge_iff hG hA _ _).mp e2
      obtain ⟨u', y, rfl, rfl⟩ := G.exists_random_of_edge hG e1'
      have hul : u' ∈ G.pearlLatents := G.mem_pearlLatents.mpr fun ho =>
        Finset.disjoint_left.mp G.obs_unobs_disjoint ho
          ((G.mem_induce_unobserved_iff A _).mp hu).1
      have huA : u' ∈ G.pearlLift A := (mem_pearlLift G).mpr (Or.inr ⟨hul, y, hyA, e1'⟩)
      have hyA' : y ∈ G.pearlLift A := (mem_pearlLift G).mpr (Or.inl hyA)
      have hxA' : x ∈ G.pearlLift A := (mem_pearlLift G).mpr (Or.inl hxA)
      exact ((ih y rfl).tail ⟨hyA', huA, Or.inr ⟨hul, e1'⟩⟩).tail
        ⟨huA, hxA', Or.inl ⟨hul, e2'⟩⟩
  have hc₀lift : c₀' ∈ G.pearlLift C := (mem_pearlLift G).mpr (Or.inl hc₀)
  ext n
  rw [mem_ccIn_iff _ _ (G.pearlLift_mono hCA)]
  constructor
  · rintro ⟨c, hc, h⟩
    induction h with
    | refl => exact G.pearlLift_mono hCK hc
    | @tail x y _ hstep ih =>
      obtain ⟨_, hyA, hlat⟩ := hstep
      rcases hlat with ⟨hxl, e⟩ | ⟨hyl, e⟩
      · -- `x` is latent with an edge into `y`; it joins `y` to the component.
        have hyl : y ∉ G.pearlLatents := fun hl => G.pearlLatents_root y hl x e
        have hyA' : SWIGNode.random y ∈ A := (G.mem_pearlLift_of_notMem_pearlLatents hyl).mp hyA
        rcases (mem_pearlLift G).mp ih with hxK | ⟨_, b, hbK, eb⟩
        · exact absurd (hKA _ hxK) fun h => (G.mem_pearlLatents.mp hxl) (hA h)
        · refine (mem_pearlLift G).mpr (Or.inl ((hK _).mpr ?_))
          by_cases hby : b = y
          · subst hby
            exact (hK _).mp hbK
          · exact bidirectedReachable.step ((hK _).mp hbK)
              ⟨fun h => hby (SWIGNode.random.inj h), _, hlatU hxl hyA' e,
                hlatE hxl (hKA _ hbK) eb, hlatE hxl hyA' e⟩
      · -- `y` is a latent parent of `x`, which lies in the component.
        have hxl : x ∉ G.pearlLatents := fun hl => G.pearlLatents_root x hl y e
        have hxK : SWIGNode.random x ∈ (G.induce A).cComponentOf (SWIGNode.random c₀') :=
          (G.mem_pearlLift_of_notMem_pearlLatents hxl).mp ih
        exact (mem_pearlLift G).mpr (Or.inr ⟨hyl, x, hxK, e⟩)
  · intro hn
    rcases (mem_pearlLift G).mp hn with hnK | ⟨hnl, b, hbK, e⟩
    · exact ⟨c₀', hc₀lift, hreach _ ((hK _).mp hnK) n rfl⟩
    · have hbA := hKA _ hbK
      have hbA' : b ∈ G.pearlLift A := (mem_pearlLift G).mpr (Or.inl hbA)
      have hnA : n ∈ G.pearlLift A := (mem_pearlLift G).mpr (Or.inr ⟨hnl, b, hbA, e⟩)
      exact ⟨c₀', hc₀lift, (hreach _ ((hK _).mp hbK) b rfl).tail ⟨hbA', hnA, Or.inr ⟨hnl, e⟩⟩⟩

/-- For [a standard single-world intervention graph](hyp:G,hG) and [two nodes](hyp:v,w),
[the second is bidirected-reachable from the first in the graph induced on all observed
nodes exactly when it is so in the original graph](goal). -/
theorem induce_observed_bidirectedReachable_iff (G : SWIGGraph N) (hG : G.isStandard)
    (v w : SWIGNode N) :
    (G.induce G.observed).bidirectedReachable v w ↔ G.bidirectedReachable v w := by
  have hobs : (G.induce G.observed).observed = G.observed := Finset.inter_self _
  have hedge : ∀ x y, (G.induce G.observed).dag.edge x y ↔ G.dag.edge x y := fun x y =>
    (G.induce_edge_iff hG (subset_refl _) x y).trans
      ⟨fun h => h.1, fun e => ⟨e, G.observed_of_edge e, id⟩⟩
  have hunobs : ∀ u y, G.dag.edge u y →
      (u ∈ (G.induce G.observed).unobserved ↔ u ∈ G.unobserved) := fun u y e =>
    (G.mem_induce_unobserved_iff _ u).trans
      ⟨fun h => h.1, fun h => ⟨h, y, Finset.mem_inter.mpr
        ⟨G.observed_of_edge e, G.observed_of_edge e⟩, e⟩⟩
  constructor
  · intro h
    induction h with
    | refl hv => exact bidirectedReachable.refl (hobs ▸ hv)
    | step _ hconf ih =>
      obtain ⟨hne, u, hu, e1, e2⟩ := hconf
      have e1' := (hedge _ _).mp e1
      exact bidirectedReachable.step ih
        ⟨hne, u, (hunobs u _ e1').mp hu, e1', (hedge _ _).mp e2⟩
  · intro h
    induction h with
    | refl hv => exact bidirectedReachable.refl (hobs.symm ▸ hv)
    | step _ hconf ih =>
      obtain ⟨hne, u, hu, e1, e2⟩ := hconf
      exact bidirectedReachable.step ih
        ⟨hne, u, (hunobs u _ e1).mpr hu, (hedge _ _).mpr e1, (hedge _ _).mpr e2⟩

/-- A latent step of the translation joins two vertices of the lift of the observed
nodes. -/
theorem mem_pearlLift_observed_of_latStep (G : SWIGGraph N) {x y : N}
    (h : latStep G.toPearlDAG G.pearlLatents x y) :
    x ∈ G.pearlLift G.observed ∧ y ∈ G.pearlLift G.observed := by
  rcases h with ⟨hx, e⟩ | ⟨hy, e⟩
  · exact ⟨(mem_pearlLift G).mpr (Or.inr ⟨hx, y, G.observed_of_edge e, e⟩),
      (mem_pearlLift G).mpr (Or.inl (G.observed_of_edge e))⟩
  · exact ⟨(mem_pearlLift G).mpr (Or.inl (G.observed_of_edge e)),
      (mem_pearlLift G).mpr (Or.inr ⟨hy, x, G.observed_of_edge e, e⟩)⟩

/-- **Latent closures in the whole graph.** For [a standard single-world intervention
graph](hyp:G,hG), [a set of observed nodes](hyp:C,hC) and [a node of it](hyp:c₀,hc₀) from
which [every node of the set is bidirected-reachable](hyp:hconn), [the PearlDoCalculus
latent closure of the lift of the set inside all vertices is the lift of the c-component
of that node](goal). -/
theorem ccIn_univ_pearlLift (G : SWIGGraph N) (hG : G.isStandard)
    {C : Finset (SWIGNode N)} (hC : C ⊆ G.observed) {c₀ : SWIGNode N} (hc₀ : c₀ ∈ C)
    (hconn : ∀ c ∈ C, G.bidirectedReachable c₀ c) :
    ccIn G.toPearlDAG G.pearlLatents Finset.univ (G.pearlLift C) =
      G.pearlLift (G.cComponentOf c₀) := by
  have hc₀o : c₀ ∈ G.observed := hC hc₀
  have hcomp : (G.induce G.observed).cComponentOf c₀ = G.cComponentOf c₀ := by
    have hc₀i : c₀ ∈ (G.induce G.observed).observed := Finset.mem_inter.mpr ⟨hc₀o, hc₀o⟩
    ext v
    rw [(G.induce G.observed).mem_cComponentOf_iff_reachable hc₀i,
      G.mem_cComponentOf_iff_reachable hc₀o, G.induce_observed_bidirectedReachable_iff hG]
  have hsame : ccIn G.toPearlDAG G.pearlLatents Finset.univ (G.pearlLift C) =
      ccIn G.toPearlDAG G.pearlLatents (G.pearlLift G.observed) (G.pearlLift C) := by
    ext n
    rw [mem_ccIn_iff _ _ (Finset.subset_univ _), mem_ccIn_iff _ _ (G.pearlLift_mono hC)]
    constructor
    · rintro ⟨c, hc, h⟩
      refine ⟨c, hc, reflTransGen_of_imp (fun x y e => ?_) h⟩
      obtain ⟨hx, hy⟩ := G.mem_pearlLift_observed_of_latStep e.2.2
      exact ⟨hx, hy, e.2.2⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨c, hc, reflTransGen_of_imp
        (fun x y e => ⟨Finset.mem_univ x, Finset.mem_univ y, e.2.2⟩) h⟩
  rw [hsame, G.ccIn_pearlLift hG (subset_refl _) hC hc₀
    (fun c hc => (G.induce_observed_bidirectedReachable_iff hG _ _).mpr (hconn c hc)), hcomp]

end Causalean.Graph.SWIGGraph
