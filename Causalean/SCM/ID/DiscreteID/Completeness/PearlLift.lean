/-
Copyright (c) 2026 Johan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan, Claude
-/

module

public import Causalean.Graph.Induce
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlClosure
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlGraph

/-! # Lifted node sets and the ancestor step of IDENTIFY

Causalean's IDENTIFY recursion (`cFactorReachableRecB`) works with sets of observed nodes.
PearlDoCalculus's `IdAlgo.identifyN` works with vertex sets that also contain latents. The
two meet through the **lift** of an observed set `S`: the indices of `S` together with every
latent parent of them (`SWIGGraph.pearlLift`). Different observed sets have different lifts
(`pearlLift_inj`), so comparing lifted sets is the same as comparing observed sets.

**The ancestor step.** Causalean's step takes the observed ancestors of `C` in the SWIG
graph induced on `T` (`inducedAncestral G T C`, which unfolds to
`(G.induce T).dag.ancestralSet C ∩ (G.induce T).observed`). PearlDoCalculus's step takes
`ancIn G T C`, the ancestors of `C` inside `T`. On lifts they agree:
`ancIn_pearlLift` says that the PearlDoCalculus step on the lifts of `T` and `C` is the lift
of the Causalean step. The reason is that latents are roots: a directed path inside the
lift of `T` can start at a latent but never pass through one, so its other vertices are
observed nodes of `T`, and those paths are the paths of the induced SWIG graph
(`induce_isAncestor_random_iff`).

## Main definitions and results

* `Completeness.reflTransGen_of_imp`
* `SWIGGraph.pearlLift`, `SWIGGraph.mem_pearlLift`, `SWIGGraph.pearlLift_inj`
* `SWIGGraph.induce_edge_iff`, `SWIGGraph.induce_isAncestor_random_iff`
* `SWIGGraph.mem_induceAncestral_random_iff`, `SWIGGraph.ancIn_pearlLift`
-/

@[expose] public section

namespace Causalean.SCM.ID.Completeness

/-- A possibly empty chain of steps of one relation is a chain of steps of any larger
relation. -/
theorem reflTransGen_of_imp {α : Type*} {r p : α → α → Prop} (hrp : ∀ a b, r a b → p a b)
    {a b : α} (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact ih.tail (hrp _ _ e)

end Causalean.SCM.ID.Completeness

namespace Causalean.Graph.SWIGGraph

open Causalean.SCM.ID.Completeness IdAlgo

variable {N : Type*} [DecidableEq N] [Fintype N]

/-- For [a single-world intervention graph](hyp:G) and [a set of its nodes](hyp:S), [the
lift of the set](goal) is the set of base variables whose random copy lies in the node set,
together with every latent variable of the translation that has an edge into one of them.
-/
def pearlLift (G : SWIGGraph N) (S : Finset (SWIGNode N)) : Finset N :=
  SWIGNode.randomIndex S ∪
    G.pearlLatents.filter (fun u => ∃ b ∈ SWIGNode.randomIndex S, G.toPearlDAG.edge u b)

/-- A base variable lies in the lift of a node set exactly when its random copy lies in the
set, or it is latent and has an edge into the random copy of a variable of the set. -/
theorem mem_pearlLift (G : SWIGGraph N) {S : Finset (SWIGNode N)} {n : N} :
    n ∈ G.pearlLift S ↔ SWIGNode.random n ∈ S ∨
      (n ∈ G.pearlLatents ∧ ∃ b, SWIGNode.random b ∈ S ∧ G.toPearlDAG.edge n b) := by
  simp only [pearlLift, Finset.mem_union, Finset.mem_filter, SWIGNode.mem_randomIndex]

/-- A variable that is not latent lies in the lift of a node set exactly when its random
copy lies in the set. -/
theorem mem_pearlLift_of_notMem_pearlLatents (G : SWIGGraph N) {S : Finset (SWIGNode N)}
    {n : N} (hn : n ∉ G.pearlLatents) : n ∈ G.pearlLift S ↔ SWIGNode.random n ∈ S := by
  rw [mem_pearlLift]
  exact ⟨fun h => h.resolve_right (fun h' => hn h'.1), Or.inl⟩

/-- The random index set of a node set lies inside its lift. -/
theorem randomIndex_subset_pearlLift (G : SWIGGraph N) (S : Finset (SWIGNode N)) :
    SWIGNode.randomIndex S ⊆ G.pearlLift S :=
  Finset.subset_union_left

/-- For [a single-world intervention graph](hyp:G) and [a node set contained in
another](hyp:h), [the lift of the first lies inside the lift of the second](goal). -/
theorem pearlLift_mono (G : SWIGGraph N) {S S' : Finset (SWIGNode N)} (h : S ⊆ S') :
    G.pearlLift S ⊆ G.pearlLift S' := by
  intro n hn
  rw [mem_pearlLift] at hn ⊢
  rcases hn with hn | ⟨hl, b, hb, e⟩
  · exact Or.inl (h hn)
  · exact Or.inr ⟨hl, b, h hb, e⟩

/-- A variable whose random copy is observed is not latent. -/
theorem notMem_pearlLatents_of_observed (G : SWIGGraph N) {n : N}
    (h : SWIGNode.random n ∈ G.observed) : n ∉ G.pearlLatents :=
  fun hl => (G.mem_pearlLatents.mp hl) h

/-- For [a single-world intervention graph](hyp:G) and [two sets of observed
nodes](hyp:hS,hS'), [their lifts are equal exactly when the sets are equal](goal). -/
theorem pearlLift_inj (G : SWIGGraph N) {S S' : Finset (SWIGNode N)} (hS : S ⊆ G.observed)
    (hS' : S' ⊆ G.observed) : G.pearlLift S = G.pearlLift S' ↔ S = S' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  ext v
  constructor
  · intro hv
    obtain ⟨n, rfl⟩ := G.observed_is_random v (hS hv)
    have hn := G.notMem_pearlLatents_of_observed (hS hv)
    exact (G.mem_pearlLift_of_notMem_pearlLatents hn).mp
      (h ▸ (G.mem_pearlLift_of_notMem_pearlLatents hn).mpr hv)
  · intro hv
    obtain ⟨n, rfl⟩ := G.observed_is_random v (hS' hv)
    have hn := G.notMem_pearlLatents_of_observed (hS' hv)
    exact (G.mem_pearlLift_of_notMem_pearlLatents hn).mp
      (h.symm ▸ (G.mem_pearlLift_of_notMem_pearlLatents hn).mpr hv)

/-- For [a standard single-world intervention graph](hyp:G,hG), [a set of observed
nodes](hyp:T,hT) and [two nodes](hyp:u,v), [the SWIG graph induced on the set has an edge
from the first node to the second exactly when the original graph has that edge, the second
node lies in the set, and the first lies in the set if it is observed](goal).

An unobserved tail is kept by `induce` because it has an edge into the retained set. -/
theorem induce_edge_iff (G : SWIGGraph N) (hG : G.isStandard) {T : Finset (SWIGNode N)}
    (hT : T ⊆ G.observed) (u v : SWIGNode N) :
    (G.induce T).dag.edge u v ↔
      G.dag.edge u v ∧ v ∈ T ∧ (u ∈ G.observed → u ∈ T) := by
  have hf : G.fixed = ∅ := hG
  have hact : ∀ w, w ∈ G.fixed.filter (fun s => iotaMap s ∈ T ∩ G.observed) ∪
      (T ∩ G.observed) ∪
        G.unobserved.filter (fun u => ∃ x ∈ T ∩ G.observed, G.dag.edge u x) ↔
      w ∈ T ∨ (w ∈ G.unobserved ∧ ∃ x ∈ T, G.dag.edge w x) := by
    intro w
    simp only [hf, Finset.filter_empty, Finset.empty_union, Finset.mem_union,
      Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨hu, x, ⟨hx, _⟩, e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hu, x, hx, e⟩
    · rintro (h | ⟨hu, x, hx, e⟩)
      · exact Or.inl ⟨h, hT h⟩
      · exact Or.inr ⟨hu, x, ⟨hx, hT hx⟩, e⟩
  have hdisj : ∀ w, w ∈ G.observed → w ∉ G.unobserved := fun w h₁ h₂ =>
    Finset.disjoint_left.mp G.obs_unobs_disjoint h₁ h₂
  constructor
  · intro h
    obtain ⟨e, hu, hv⟩ := (G.inducedDag_edge_iff _ u v).mp h
    have hvobs := G.observed_of_edge e
    refine ⟨e, ?_, ?_⟩
    · rcases (hact v).mp hv with hv | ⟨hv, _⟩
      · exact hv
      · exact absurd hv (hdisj v hvobs)
    · intro huobs
      rcases (hact u).mp hu with hu | ⟨hu, _⟩
      · exact hu
      · exact absurd hu (hdisj u huobs)
  · rintro ⟨e, hvT, hu⟩
    refine (G.inducedDag_edge_iff _ u v).mpr ⟨e, (hact u).mpr ?_, (hact v).mpr (Or.inl hvT)⟩
    by_cases huobs : u ∈ G.observed
    · exact Or.inl (hu huobs)
    · have hcl := (G.dag_edges_classified u v e).1
      rw [hf, Finset.empty_union, Finset.mem_union] at hcl
      exact Or.inr ⟨hcl.resolve_left huobs, v, hvT, e⟩

/-- The last vertex of a nonempty path inside a set lies in the set. -/
theorem mem_of_transGen_ancInRel {V : Type*} [DecidableEq V] [Fintype V]
    {D : PearlDoCalculus.DAG V} {T : Finset V} {x y : V}
    (h : Relation.TransGen (ancInRel D T) x y) : y ∈ T := by
  cases h with
  | single e => exact e.2.1
  | tail _ e => exact e.2.1

/-- For [a standard single-world intervention graph](hyp:G,hG), [a set of observed
nodes](hyp:T,hT) and [two base variables](hyp:a,b), [the first of which has its random copy
in the set](hyp:ha), [the random copy of the first is an ancestor of the random copy of the
second in the SWIG graph induced on the set exactly when the first reaches the second by a
directed path of the translation inside the random index set of the set](goal). -/
theorem induce_isAncestor_random_iff (G : SWIGGraph N) (hG : G.isStandard)
    {T : Finset (SWIGNode N)} (hT : T ⊆ G.observed) {a b : N}
    (ha : SWIGNode.random a ∈ T) :
    (G.induce T).dag.isAncestor (SWIGNode.random a) (SWIGNode.random b) ↔
      Relation.TransGen (ancInRel G.toPearlDAG (SWIGNode.randomIndex T)) a b := by
  constructor
  · intro h
    suffices key : ∀ v, (G.induce T).dag.isAncestor (SWIGNode.random a) v →
        ∀ c, v = SWIGNode.random c →
          Relation.TransGen (ancInRel G.toPearlDAG (SWIGNode.randomIndex T)) a c from
      key _ h b rfl
    intro v hv
    induction hv with
    | edge e =>
      intro c hc
      subst hc
      obtain ⟨e', hcT, _⟩ := (G.induce_edge_iff hG hT _ _).mp e
      exact Relation.TransGen.single
        ⟨SWIGNode.mem_randomIndex.mpr ha, SWIGNode.mem_randomIndex.mpr hcT, e'⟩
    | @trans w _ _ e ih =>
      intro c hc
      subst hc
      obtain ⟨e', hcT, _⟩ := (G.induce_edge_iff hG hT _ _).mp e
      obtain ⟨d, _, rfl, _⟩ := G.exists_random_of_edge hG e'
      have hp := ih d rfl
      exact hp.tail ⟨mem_of_transGen_ancInRel hp, SWIGNode.mem_randomIndex.mpr hcT, e'⟩
  · intro h
    induction h with
    | single e =>
      exact DAG.isAncestor.edge ((G.induce_edge_iff hG hT _ _).mpr
        ⟨e.2.2, SWIGNode.mem_randomIndex.mp e.2.1,
          fun _ => SWIGNode.mem_randomIndex.mp e.1⟩)
    | tail _ e ih =>
      exact DAG.isAncestor.trans ih ((G.induce_edge_iff hG hT _ _).mpr
        ⟨e.2.2, SWIGNode.mem_randomIndex.mp e.2.1,
          fun _ => SWIGNode.mem_randomIndex.mp e.1⟩)

/-- For [a standard single-world intervention graph](hyp:G,hG), [a set of observed
nodes](hyp:T,hT), [a subset of it](hyp:C,hCT) and [a base variable](hyp:b), [the random
copy of the variable is an observed ancestor of the subset in the graph induced on the set
exactly when the variable's random copy lies in the set and the variable reaches some
variable of the subset by a possibly empty directed path of the translation inside the
random index set of the set](goal).

The left side is the membership of the random copy in Causalean's
`inducedAncestral G T C`. -/
theorem mem_induceAncestral_random_iff (G : SWIGGraph N) (hG : G.isStandard)
    {T C : Finset (SWIGNode N)} (hT : T ⊆ G.observed) (hCT : C ⊆ T) (b : N) :
    SWIGNode.random b ∈ (G.induce T).dag.ancestralSet C ∩ (G.induce T).observed ↔
      b ∈ SWIGNode.randomIndex T ∧ ∃ c ∈ SWIGNode.randomIndex C,
        Relation.ReflTransGen (ancInRel G.toPearlDAG (SWIGNode.randomIndex T)) b c := by
  have hobs : (G.induce T).observed = T ∩ G.observed := rfl
  rw [Finset.mem_inter, hobs, Finset.mem_inter, SWIGNode.mem_randomIndex]
  constructor
  · rintro ⟨hA, hbT, _⟩
    refine ⟨hbT, ?_⟩
    rcases Finset.mem_union.mp hA with hC | hanc
    · exact ⟨b, SWIGNode.mem_randomIndex.mpr hC, Relation.ReflTransGen.refl⟩
    · obtain ⟨v, hvC, hbv⟩ := by
        simpa only [DAG.ancestorsSet, Finset.mem_filter, Finset.mem_univ, true_and]
          using hanc
      obtain ⟨c, rfl⟩ := G.observed_is_random v (hT (hCT hvC))
      exact ⟨c, SWIGNode.mem_randomIndex.mpr hvC,
        ((G.induce_isAncestor_random_iff hG hT hbT).mp hbv).to_reflTransGen⟩
  · rintro ⟨hbT, c, hcC, h⟩
    refine ⟨?_, hbT, hT hbT⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with hcb | h
    · subst hcb
      exact Finset.mem_union_left _ (SWIGNode.mem_randomIndex.mp hcC)
    · refine Finset.mem_union_right _ ?_
      simp only [DAG.ancestorsSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨_, SWIGNode.mem_randomIndex.mp hcC,
        (G.induce_isAncestor_random_iff hG hT hbT).mpr h⟩

/-- A path inside the lift of a set of observed nodes that starts at a non-latent vertex
stays inside the random index set of the set. -/
theorem reflTransGen_ancInRel_pearlLift (G : SWIGGraph N) {T : Finset (SWIGNode N)}
    {m c : N} (h : Relation.ReflTransGen (ancInRel G.toPearlDAG (G.pearlLift T)) m c)
    (hm : m ∈ SWIGNode.randomIndex T) :
    Relation.ReflTransGen (ancInRel G.toPearlDAG (SWIGNode.randomIndex T)) m c ∧
      c ∈ SWIGNode.randomIndex T := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, hm⟩
  | @tail x y _ e ih =>
    have hy : y ∉ G.pearlLatents := fun hl => G.pearlLatents_root y hl x e.2.2
    have hyT : y ∈ SWIGNode.randomIndex T :=
      SWIGNode.mem_randomIndex.mpr ((G.mem_pearlLift_of_notMem_pearlLatents hy).mp e.2.1)
    exact ⟨ih.1.tail ⟨ih.2, hyT, e.2.2⟩, hyT⟩

/-- **The ancestor step on lifts.** For [a standard single-world intervention
graph](hyp:G,hG), [a set of observed nodes](hyp:T,hT) and [a subset of it](hyp:C,hCT),
[the PearlDoCalculus ancestors of the lift of the subset inside the lift of the set are the
lift of the observed ancestors of the subset in the SWIG graph induced on the set](goal).

The right side is the lift of Causalean's `inducedAncestral G T C`, which unfolds to the
set written here. -/
theorem ancIn_pearlLift (G : SWIGGraph N) (hG : G.isStandard) {T C : Finset (SWIGNode N)}
    (hT : T ⊆ G.observed) (hCT : C ⊆ T) :
    ancIn G.toPearlDAG (G.pearlLift T) (G.pearlLift C) =
      G.pearlLift ((G.induce T).dag.ancestralSet C ∩ (G.induce T).observed) := by
  have hCA : C ⊆ (G.induce T).dag.ancestralSet C ∩ (G.induce T).observed := by
    intro v hv
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_union_left _ hv, Finset.mem_inter.mpr ⟨hCT hv, hT (hCT hv)⟩⟩
  have hsub : SWIGNode.randomIndex T ⊆ G.pearlLift T := G.randomIndex_subset_pearlLift T
  have hmono : ∀ {x y : N},
      Relation.ReflTransGen (ancInRel G.toPearlDAG (SWIGNode.randomIndex T)) x y →
      Relation.ReflTransGen (ancInRel G.toPearlDAG (G.pearlLift T)) x y := fun h =>
    reflTransGen_of_imp (fun _ _ e => ⟨hsub e.1, hsub e.2.1, e.2.2⟩) h
  ext n
  rw [mem_ancIn_iff _ (G.pearlLift_mono hCT), mem_pearlLift]
  constructor
  · rintro ⟨c, hc, h⟩
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨m, ⟨hn, hm, e⟩, hmc⟩
    · exact (mem_pearlLift G).mp (G.pearlLift_mono hCA hc)
    · have hml : m ∉ G.pearlLatents := fun hl => G.pearlLatents_root m hl n e
      have hmT : m ∈ SWIGNode.randomIndex T :=
        SWIGNode.mem_randomIndex.mpr ((G.mem_pearlLift_of_notMem_pearlLatents hml).mp hm)
      obtain ⟨hpath, hcT⟩ := G.reflTransGen_ancInRel_pearlLift hmc hmT
      have hcl : c ∉ G.pearlLatents :=
        G.notMem_pearlLatents_of_observed (hT (SWIGNode.mem_randomIndex.mp hcT))
      have hcC : c ∈ SWIGNode.randomIndex C :=
        SWIGNode.mem_randomIndex.mpr ((G.mem_pearlLift_of_notMem_pearlLatents hcl).mp hc)
      have hmA := (G.mem_induceAncestral_random_iff hG hT hCT m).mpr ⟨hmT, c, hcC, hpath⟩
      by_cases hnl : n ∈ G.pearlLatents
      · exact Or.inr ⟨hnl, m, hmA, e⟩
      · have hnT : n ∈ SWIGNode.randomIndex T :=
          SWIGNode.mem_randomIndex.mpr ((G.mem_pearlLift_of_notMem_pearlLatents hnl).mp hn)
        exact Or.inl ((G.mem_induceAncestral_random_iff hG hT hCT n).mpr
          ⟨hnT, c, hcC, Relation.ReflTransGen.head ⟨hnT, hmT, e⟩ hpath⟩)
  · rintro (hnA | ⟨hnl, b, hbA, e⟩)
    · obtain ⟨_, c, hcC, h⟩ := (G.mem_induceAncestral_random_iff hG hT hCT n).mp hnA
      exact ⟨c, G.randomIndex_subset_pearlLift C hcC, hmono h⟩
    · obtain ⟨hbT, c, hcC, h⟩ := (G.mem_induceAncestral_random_iff hG hT hCT b).mp hbA
      have hnT : n ∈ G.pearlLift T :=
        (mem_pearlLift G).mpr (Or.inr ⟨hnl, b, SWIGNode.mem_randomIndex.mp hbT, e⟩)
      exact ⟨c, G.randomIndex_subset_pearlLift C hcC,
        Relation.ReflTransGen.head ⟨hnT, hsub hbT, e⟩ (hmono h)⟩

end Causalean.Graph.SWIGGraph
