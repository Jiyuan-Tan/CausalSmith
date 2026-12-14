/-
Copyright (c) 2026 Johan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan, Claude
-/

module

public import Causalean.Graph.SWIGSplitMono
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlComponent

/-! # The split graph and the cut graph

Both ID checks begin by taking the ancestors of the outcome `Y` after intervening on `X`.
Causalean splits the SWIG graph at `X` (`SWIGGraph.splitMono`): the random copy of each
`x ∈ X` keeps its incoming edges and loses its outgoing ones, which move to the fixed copy.
It then takes the ancestral set of `Y` and the c-components of the graph induced on it.
PearlDoCalculus removes the edges into `X` (`DoCalculus.cutIn`, the graph `G_{X̄}`), takes
the ancestors `S₀` of `Y` there with `IdAlgo.ancIn`, and for every observed `y ∈ S₀ ∖ X`
the block `IdAlgo.ccIn (G_{X̄}) U S₀ {y}`.

**Ancestors (`mem_ancestralSet_splitMono_random_iff`).** The random copy of `v` is in the
split graph's ancestral set of `Y` exactly when `v ∈ S₀` and `v ∉ X`. On a path to `Y`
that starts outside `X`, both conditions say that no vertex lies in `X`: the split graph
forbids it at the tails of edges, the cut graph at the heads, and the two ends are outside
`X` (the outcomes by hypothesis).

**C-components (`splitMono_induce_bidirectedReachable_iff`).** The split leaves the edges
out of latents unchanged, because `X` is observed. So bidirected reachability in the split
graph induced on a node set `R` is bidirected reachability in the original graph induced
on the observed part of `R`.

**Blocks (`ccIn_cutIn_eq_pearlLift`).** For an observed node `y` of that ancestral set,
the block of `y` is the lift of `y`'s c-component in the graph induced on the observed
ancestors (`A` below). A latent step of `G_{X̄}` inside `S₀` never touches `X`, and the
latents of `S₀` are exactly the latent parents of the observed nodes of `A`, so the latent
closures agree with `ccIn_pearlLift`.

The nodes of a c-component `K` stay connected inside the graph induced on `K` itself
(`induce_bidirectedReachable_cComponentOf`), which is the connectivity hypothesis of the
IDENTIFY comparison `cFactorReachableRecB_eq_identifyN`.

## Main results

* `Completeness.cutIn_edge_iff`
* `SWIGGraph.induce_edge_of_mem_unobserved_iff`, `SWIGGraph.induce_directlyConfounded_iff`
* `SWIGGraph.induce_bidirectedReachable_cComponentOf`
* `SWIGGraph.splitMono_edge_random_iff`, `SWIGGraph.splitMono_not_edge_fixed`
* `SWIGGraph.mem_ancestralSet_splitMono_random_iff`
* `SWIGGraph.splitMono_induce_bidirectedReachable_iff`,
  `SWIGGraph.splitMono_induce_cComponentOf_eq`
* `SWIGGraph.ccIn_cutIn_eq_pearlLift`
-/

@[expose] public section

namespace Causalean.SCM.ID.Completeness

/-- An edge of the graph with the edges into a set removed is an edge of the graph whose
head is outside the set. -/
theorem cutIn_edge_iff {V : Type*} [DecidableEq V] [Fintype V] {D : PearlDoCalculus.DAG V}
    {X : Finset V} {a b : V} : (DoCalculus.cutIn D X).edge a b ↔ D.edge a b ∧ b ∉ X :=
  Iff.rfl

end Causalean.SCM.ID.Completeness

namespace Causalean.Graph.SWIGGraph

open Causalean.SCM.ID.Completeness IdAlgo Identification.CFactor

variable {N : Type*} [DecidableEq N] [Fintype N]

/-! ### Confounding in induced graphs -/

/-- For [a single-world intervention graph](hyp:M), [a node set](hyp:R), [an unobserved
node](hyp:u,hu) and [a node](hyp:v), [the graph induced on the set has an edge from the
unobserved node to the other node exactly when the original graph has that edge and the
other node is an observed node of the set](goal). -/
theorem induce_edge_of_mem_unobserved_iff (M : SWIGGraph N) (R : Finset (SWIGNode N))
    {u : SWIGNode N} (hu : u ∈ M.unobserved) (v : SWIGNode N) :
    (M.induce R).dag.edge u v ↔ M.dag.edge u v ∧ v ∈ R ∩ M.observed := by
  constructor
  · intro h
    obtain ⟨e, _, hv⟩ := (M.inducedDag_edge_iff _ u v).mp h
    have hvo : v ∈ M.observed := M.observed_of_edge e
    refine ⟨e, ?_⟩
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨n, rfl⟩ := M.fixed_is_fixed v (Finset.mem_filter.mp hv).1
        obtain ⟨m, hm⟩ := M.observed_is_random _ hvo
        cases hm
      · exact hv
    · exact absurd (Finset.mem_filter.mp hv).1
        (Finset.disjoint_left.mp M.obs_unobs_disjoint hvo)
  · rintro ⟨e, hv⟩
    refine (M.inducedDag_edge_iff _ u v).mpr ⟨e, ?_, ?_⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, v, hv, e⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)

/-- For [a single-world intervention graph](hyp:M), [a node set](hyp:R) and [two
nodes](hyp:v,w), [the two nodes are directly confounded in the graph induced on the set
exactly when they are distinct observed nodes of the set with a common unobserved parent in
the original graph](goal). -/
theorem induce_directlyConfounded_iff (M : SWIGGraph N) (R : Finset (SWIGNode N))
    (v w : SWIGNode N) :
    (M.induce R).directlyConfounded v w ↔
      v ≠ w ∧ ∃ u ∈ M.unobserved, M.dag.edge u v ∧ M.dag.edge u w ∧
        v ∈ R ∩ M.observed ∧ w ∈ R ∩ M.observed := by
  constructor
  · rintro ⟨hne, u, hu, e1, e2⟩
    have hu' := ((M.mem_induce_unobserved_iff R u).mp hu).1
    obtain ⟨e1, hv⟩ := (M.induce_edge_of_mem_unobserved_iff R hu' v).mp e1
    obtain ⟨e2, hw⟩ := (M.induce_edge_of_mem_unobserved_iff R hu' w).mp e2
    exact ⟨hne, u, hu', e1, e2, hv, hw⟩
  · rintro ⟨hne, u, hu, e1, e2, hv, hw⟩
    exact ⟨hne, u, (M.mem_induce_unobserved_iff R u).mpr ⟨hu, v, hv, e1⟩,
      (M.induce_edge_of_mem_unobserved_iff R hu v).mpr ⟨e1, hv⟩,
      (M.induce_edge_of_mem_unobserved_iff R hu w).mpr ⟨e2, hw⟩⟩

/-- For [a single-world intervention graph](hyp:G), [a node set](hyp:A) and [a node
observed in the graph induced on it](hyp:c₀,hc₀), whenever
[another node is bidirected-reachable from it in that induced graph](hyp:h), [it is also
bidirected-reachable from it in the graph induced on the c-component of the first node
there](goal). -/
theorem induce_bidirectedReachable_cComponentOf (G : SWIGGraph N) {A : Finset (SWIGNode N)}
    {c₀ v : SWIGNode N} (hc₀ : c₀ ∈ (G.induce A).observed)
    (h : (G.induce A).bidirectedReachable c₀ v) :
    (G.induce ((G.induce A).cComponentOf c₀)).bidirectedReachable c₀ v := by
  have hK : ∀ x, (G.induce A).bidirectedReachable c₀ x →
      x ∈ (G.induce A).cComponentOf c₀ ∩ G.observed := fun x hx =>
    Finset.mem_inter.mpr ⟨((G.induce A).mem_cComponentOf_iff_reachable hc₀).mpr hx,
      (Finset.mem_inter.mp ((G.induce A).bidirectedReachable_observed_right hx)).2⟩
  induction h with
  | refl hv => exact bidirectedReachable.refl (hK _ (bidirectedReachable.refl hv))
  | @step w x hprev hconf ih =>
    obtain ⟨hne, u, hu, e1, e2, _, _⟩ := (G.induce_directlyConfounded_iff A w x).mp hconf
    exact bidirectedReachable.step ih ((G.induce_directlyConfounded_iff _ w x).mpr
      ⟨hne, u, hu, e1, e2, hK w hprev, hK x (bidirectedReachable.step hprev hconf)⟩)

/-! ### Edges of the split graph -/

/-- For [a single-world intervention graph](hyp:G), [an intervention set](hyp:X) whose
[random copies are observed](hyp:hObs) and [whose fixed copies are not yet fixed](hyp:hFix),
[a base variable](hyp:a) and [a node](hyp:w), [the split graph has an edge from the random
copy of the variable to the node exactly when the variable is not intervened on and the
original graph has that edge](goal). -/
theorem splitMono_edge_random_iff (G : SWIGGraph N) (X : Finset N)
    (hObs : ∀ D ∈ X, SWIGNode.random D ∈ G.observed)
    (hFix : ∀ D ∈ X, SWIGNode.fixed D ∉ G.fixed) (a : N) (w : SWIGNode N) :
    (G.splitMono X hObs hFix).dag.edge (SWIGNode.random a) w ↔
      a ∉ X ∧ G.dag.edge (SWIGNode.random a) w := by
  change splitMonoEdgeRel G.dag.edge X (SWIGNode.random a) w ↔ _
  simp only [splitMonoEdgeRel]
  split_ifs with h <;> simp [h]

/-- For [a standard single-world intervention graph](hyp:G,hG), [an intervention
set](hyp:X) whose [random copies are observed](hyp:hObs) and [whose fixed copies are not
yet fixed](hyp:hFix), [a node](hyp:u) and [a base variable](hyp:d), [the split graph has
no edge from the node into the fixed copy of the variable](goal). -/
theorem splitMono_not_edge_fixed (G : SWIGGraph N) (hG : G.isStandard) (X : Finset N)
    (hObs : ∀ D ∈ X, SWIGNode.random D ∈ G.observed)
    (hFix : ∀ D ∈ X, SWIGNode.fixed D ∉ G.fixed) (u : SWIGNode N) (d : N) :
    ¬ (G.splitMono X hObs hFix).dag.edge u (SWIGNode.fixed d) := by
  have hno : ∀ x, ¬ G.dag.edge x (SWIGNode.fixed d) := fun x e => by
    obtain ⟨_, _, _, h⟩ := G.exists_random_of_edge hG e
    cases h
  change ¬ splitMonoEdgeRel G.dag.edge X u (SWIGNode.fixed d)
  cases u with
  | random a =>
    simp only [splitMonoEdgeRel]
    split_ifs
    · exact id
    · exact hno _
  | fixed b =>
    simp only [splitMonoEdgeRel]
    split_ifs
    · exact hno _
    · exact hno _

/-! ### Ancestors -/

/-- The edges of the translation with neither end in a set. -/
def edgeOutside (G : SWIGGraph N) (X : Finset N) (a b : N) : Prop :=
  G.toPearlDAG.edge a b ∧ a ∉ X ∧ b ∉ X

/-- The first vertex of a nonempty path avoiding a set is outside the set. -/
theorem notMem_of_transGen_edgeOutside_left (G : SWIGGraph N) {X : Finset N} {a c : N}
    (h : Relation.TransGen (G.edgeOutside X) a c) : a ∉ X := by
  induction h with
  | single e => exact e.2.1
  | tail _ _ ih => exact ih

/-- The last vertex of a nonempty path avoiding a set is outside the set. -/
theorem notMem_of_transGen_edgeOutside_right (G : SWIGGraph N) {X : Finset N} {a c : N}
    (h : Relation.TransGen (G.edgeOutside X) a c) : c ∉ X := by
  cases h with
  | single e => exact e.2.2
  | tail _ e => exact e.2.2

/-- For [a standard single-world intervention graph](hyp:G,hG), [an intervention
set](hyp:X) whose [random copies are observed](hyp:hObs) and [whose fixed copies are not
yet fixed](hyp:hFix), and [two base variables](hyp:a,c), [the second of which is not
intervened on](hyp:hc), [the random copy of the first is an ancestor of the random copy of
the second in the split graph exactly when a directed path of the translation leads from
the first to the second with no vertex in the intervention set](goal). -/
theorem splitMono_isAncestor_random_iff (G : SWIGGraph N) (hG : G.isStandard)
    (X : Finset N) (hObs : ∀ D ∈ X, SWIGNode.random D ∈ G.observed)
    (hFix : ∀ D ∈ X, SWIGNode.fixed D ∉ G.fixed) {a c : N} (hc : c ∉ X) :
    (G.splitMono X hObs hFix).dag.isAncestor (SWIGNode.random a) (SWIGNode.random c) ↔
      Relation.TransGen (G.edgeOutside X) a c := by
  constructor
  · intro h
    suffices key : ∀ w, (G.splitMono X hObs hFix).dag.isAncestor (SWIGNode.random a) w →
        ∀ c, w = SWIGNode.random c → c ∉ X → Relation.TransGen (G.edgeOutside X) a c from
      key _ h c rfl hc
    intro w hw
    induction hw with
    | edge e =>
      intro c hcw hc
      subst hcw
      obtain ⟨ha, e⟩ := (G.splitMono_edge_random_iff X hObs hFix _ _).mp e
      exact Relation.TransGen.single ⟨e, ha, hc⟩
    | @trans w' _ hprev e ih =>
      intro c hcw hc
      subst hcw
      cases w' with
      | fixed d =>
        exfalso
        cases hprev with
        | edge e' => exact G.splitMono_not_edge_fixed hG X hObs hFix _ d e'
        | trans _ e' => exact G.splitMono_not_edge_fixed hG X hObs hFix _ d e'
      | random d =>
        obtain ⟨hd, e⟩ := (G.splitMono_edge_random_iff X hObs hFix _ _).mp e
        exact (ih d rfl hd).tail ⟨e, hd, hc⟩
  · intro h
    clear hc
    induction h with
    | single e =>
      exact DAG.isAncestor.edge ((G.splitMono_edge_random_iff X hObs hFix _ _).mpr ⟨e.2.1, e.1⟩)
    | tail _ e ih =>
      exact DAG.isAncestor.trans ih
        ((G.splitMono_edge_random_iff X hObs hFix _ _).mpr ⟨e.2.1, e.1⟩)

/-- For [a single-world intervention graph](hyp:G), [an intervention set](hyp:X) and [a
nonempty directed path of the translation with the edges into the set removed](hyp:h) that
[starts outside the set](hyp:ha), [the path has no vertex in the set](goal). -/
theorem transGen_edgeOutside_of_cutIn (G : SWIGGraph N) {X : Finset N} {a c : N}
    (h : Relation.TransGen (ancInRel (DoCalculus.cutIn G.toPearlDAG X) Finset.univ) a c)
    (ha : a ∉ X) : Relation.TransGen (G.edgeOutside X) a c := by
  induction h with
  | single e =>
    obtain ⟨e, hb⟩ := cutIn_edge_iff.mp e.2.2
    exact Relation.TransGen.single ⟨e, ha, hb⟩
  | tail _ e ih =>
    obtain ⟨e, hc⟩ := cutIn_edge_iff.mp e.2.2
    exact ih.tail ⟨e, G.notMem_of_transGen_edgeOutside_right ih, hc⟩

/-- **Ancestors after the split.** For [a standard single-world intervention
graph](hyp:G,hG), [an intervention set](hyp:X) whose [random copies are
observed](hyp:hObs) and [whose fixed copies are not yet fixed](hyp:hFix), [an outcome set
of observed nodes](hyp:Y,hY) [containing no random copy of an intervened
variable](hyp:hXY), and [a base variable](hyp:v), [the random copy of the variable is in the
split graph's ancestral set of the outcomes exactly when the variable is a PearlDoCalculus
ancestor of the outcome indices in the graph with the edges into the intervention set
removed, and is not itself intervened on](goal). -/
theorem mem_ancestralSet_splitMono_random_iff (G : SWIGGraph N) (hG : G.isStandard)
    (X : Finset N) (hObs : ∀ D ∈ X, SWIGNode.random D ∈ G.observed)
    (hFix : ∀ D ∈ X, SWIGNode.fixed D ∉ G.fixed) {Y : Finset (SWIGNode N)}
    (hY : Y ⊆ G.observed) (hXY : ∀ d ∈ X, SWIGNode.random d ∉ Y) (v : N) :
    SWIGNode.random v ∈ (G.splitMono X hObs hFix).dag.ancestralSet Y ↔
      v ∈ ancIn (DoCalculus.cutIn G.toPearlDAG X) Finset.univ (SWIGNode.randomIndex Y) ∧
        v ∉ X := by
  have hYX : ∀ c, SWIGNode.random c ∈ Y → c ∉ X := fun c hc hcX => hXY c hcX hc
  rw [mem_ancIn_iff _ (Finset.subset_univ _)]
  constructor
  · intro h
    rcases Finset.mem_union.mp h with hvY | hanc
    · exact ⟨⟨v, SWIGNode.mem_randomIndex.mpr hvY, Relation.ReflTransGen.refl⟩, hYX v hvY⟩
    · obtain ⟨w, hwY, hvw⟩ := by
        simpa only [DAG.ancestorsSet, Finset.mem_filter, Finset.mem_univ, true_and]
          using hanc
      obtain ⟨c, rfl⟩ := G.observed_is_random w (hY hwY)
      have hp := (G.splitMono_isAncestor_random_iff hG X hObs hFix (hYX c hwY)).mp hvw
      refine ⟨⟨c, SWIGNode.mem_randomIndex.mpr hwY, ?_⟩,
        G.notMem_of_transGen_edgeOutside_left hp⟩
      exact reflTransGen_of_imp
        (fun _ _ e => ⟨Finset.mem_univ _, Finset.mem_univ _, cutIn_edge_iff.mpr ⟨e.1, e.2.2⟩⟩)
        hp.to_reflTransGen
  · rintro ⟨⟨c, hcY, h⟩, hvX⟩
    have hcY' : SWIGNode.random c ∈ Y := SWIGNode.mem_randomIndex.mp hcY
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | h
    · exact Finset.mem_union_left _ hcY'
    · refine Finset.mem_union_right _ ?_
      simp only [DAG.ancestorsSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨_, hcY', (G.splitMono_isAncestor_random_iff hG X hObs hFix (hYX c hcY')).mpr
        (G.transGen_edgeOutside_of_cutIn h hvX)⟩

/-! ### C-components of the split graph -/

/-- For [a single-world intervention graph](hyp:G), [an intervention set](hyp:X) whose
[random copies are observed](hyp:hObs) and [whose fixed copies are not yet
fixed](hyp:hFix), [a node set](hyp:R) and [two nodes](hyp:v,w), [the second is
bidirected-reachable from the first in the split graph induced on the set exactly when it
is so in the original graph induced on the observed part of the set](goal). -/
theorem splitMono_induce_bidirectedReachable_iff (G : SWIGGraph N) (X : Finset N)
    (hObs : ∀ D ∈ X, SWIGNode.random D ∈ G.observed)
    (hFix : ∀ D ∈ X, SWIGNode.fixed D ∉ G.fixed) (R : Finset (SWIGNode N))
    (v w : SWIGNode N) :
    ((G.splitMono X hObs hFix).induce R).bidirectedReachable v w ↔
      (G.induce (R ∩ G.observed)).bidirectedReachable v w := by
  set H := G.splitMono X hObs hFix
  have hHo : H.observed = G.observed := rfl
  have hHu : H.unobserved = G.unobserved := rfl
  -- An edge out of an unobserved node is the same in the split graph.
  have hedge : ∀ u x, u ∈ G.unobserved → (H.dag.edge u x ↔ G.dag.edge u x) := by
    intro u x hu
    obtain ⟨a, rfl⟩ := G.unobserved_is_random u hu
    have ha : a ∉ X := fun haX =>
      Finset.disjoint_left.mp G.obs_unobs_disjoint (hObs a haX) hu
    rw [G.splitMono_edge_random_iff X hObs hFix]
    exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
  have hmem : ∀ x, x ∈ R ∩ G.observed ↔ x ∈ R ∩ G.observed ∩ G.observed := by
    intro x
    simp only [Finset.mem_inter]
    tauto
  have hobsH : ∀ x, x ∈ (H.induce R).observed ↔ x ∈ R ∩ G.observed := fun _ => Iff.rfl
  have hobsG : ∀ x, x ∈ (G.induce (R ∩ G.observed)).observed ↔ x ∈ R ∩ G.observed :=
    fun x => (hmem x).symm
  have hconf : ∀ x y, (H.induce R).directlyConfounded x y ↔
      (G.induce (R ∩ G.observed)).directlyConfounded x y := by
    intro x y
    rw [H.induce_directlyConfounded_iff, G.induce_directlyConfounded_iff, hHu, hHo]
    constructor
    · rintro ⟨hne, u, hu, e1, e2, hx, hy⟩
      exact ⟨hne, u, hu, (hedge u x hu).mp e1, (hedge u y hu).mp e2,
        (hmem x).mp hx, (hmem y).mp hy⟩
    · rintro ⟨hne, u, hu, e1, e2, hx, hy⟩
      exact ⟨hne, u, hu, (hedge u x hu).mpr e1, (hedge u y hu).mpr e2,
        (hmem x).mpr hx, (hmem y).mpr hy⟩
  constructor
  · intro h
    induction h with
    | refl hv => exact bidirectedReachable.refl ((hobsG _).mpr ((hobsH _).mp hv))
    | step _ hc ih => exact bidirectedReachable.step ih ((hconf _ _).mp hc)
  · intro h
    induction h with
    | refl hv => exact bidirectedReachable.refl ((hobsH _).mpr ((hobsG _).mp hv))
    | step _ hc ih => exact bidirectedReachable.step ih ((hconf _ _).mpr hc)

/-- For [a single-world intervention graph](hyp:G), [an intervention set](hyp:X) whose
[random copies are observed](hyp:hObs) and [whose fixed copies are not yet
fixed](hyp:hFix), [a node set](hyp:R) and [an observed node of it](hyp:v,hv), [the
c-component of the node in the split graph induced on the set equals its c-component in the
original graph induced on the observed part of the set](goal). -/
theorem splitMono_induce_cComponentOf_eq (G : SWIGGraph N) (X : Finset N)
    (hObs : ∀ D ∈ X, SWIGNode.random D ∈ G.observed)
    (hFix : ∀ D ∈ X, SWIGNode.fixed D ∉ G.fixed) (R : Finset (SWIGNode N))
    {v : SWIGNode N} (hv : v ∈ R ∩ G.observed) :
    ((G.splitMono X hObs hFix).induce R).cComponentOf v =
      (G.induce (R ∩ G.observed)).cComponentOf v := by
  have hvH : v ∈ ((G.splitMono X hObs hFix).induce R).observed := hv
  have hvG : v ∈ (G.induce (R ∩ G.observed)).observed :=
    Finset.mem_inter.mpr ⟨hv, (Finset.mem_inter.mp hv).2⟩
  ext w
  rw [mem_cComponentOf_iff_reachable _ hvH, mem_cComponentOf_iff_reachable _ hvG,
    G.splitMono_induce_bidirectedReachable_iff X hObs hFix]

/-! ### Blocks -/

/-- **Blocks are lifted c-components.** For [a standard single-world intervention
graph](hyp:G,hG), [an intervention set](hyp:X) whose [random copies are
observed](hyp:hObs) and [whose fixed copies are not yet fixed](hyp:hFix), [an outcome set
of observed nodes](hyp:Y,hY) [containing no random copy of an intervened
variable](hyp:hXY), and [a base variable](hyp:y) [whose random copy is an observed node of
the split graph's ancestral set of the outcomes](hyp:hy), [PearlDoCalculus's block of the
variable, the latent closure of it inside its ancestors of the outcome indices in the graph
with the edges into the intervention set removed, is the lift of its c-component in the
original graph induced on the observed part of that ancestral set](goal). -/
theorem ccIn_cutIn_eq_pearlLift (G : SWIGGraph N) (hG : G.isStandard)
    (X : Finset N) (hObs : ∀ D ∈ X, SWIGNode.random D ∈ G.observed)
    (hFix : ∀ D ∈ X, SWIGNode.fixed D ∉ G.fixed) {Y : Finset (SWIGNode N)}
    (hY : Y ⊆ G.observed) (hXY : ∀ d ∈ X, SWIGNode.random d ∉ Y) {y : N}
    (hy : SWIGNode.random y ∈ (G.splitMono X hObs hFix).dag.ancestralSet Y ∩ G.observed) :
    ccIn (DoCalculus.cutIn G.toPearlDAG X) G.pearlLatents
        (ancIn (DoCalculus.cutIn G.toPearlDAG X) Finset.univ (SWIGNode.randomIndex Y)) {y} =
      G.pearlLift ((G.induce ((G.splitMono X hObs hFix).dag.ancestralSet Y ∩ G.observed)
        ).cComponentOf (SWIGNode.random y)) := by
  set A := (G.splitMono X hObs hFix).dag.ancestralSet Y ∩ G.observed with hAdef
  generalize hS₀ : ancIn (DoCalculus.cutIn G.toPearlDAG X) Finset.univ
    (SWIGNode.randomIndex Y) = S₀
  have hAo : A ⊆ G.observed := Finset.inter_subset_right
  -- Observed members of `A`, in PearlDoCalculus terms.
  have hA : ∀ b, SWIGNode.random b ∈ A ↔
      b ∈ S₀ ∧ b ∉ X ∧ SWIGNode.random b ∈ G.observed := by
    intro b
    rw [hAdef, Finset.mem_inter,
      G.mem_ancestralSet_splitMono_random_iff hG X hObs hFix hY hXY, hS₀, and_assoc]
  have hyA : SWIGNode.random y ∈ A := hy
  have hyS : y ∈ S₀ := ((hA y).mp hyA).1
  have hS₀closed : ∀ a b, G.toPearlDAG.edge a b → b ∉ X → b ∈ S₀ → a ∈ S₀ :=
    fun a b e hbX hb => by
      rw [← hS₀] at hb ⊢
      exact anc_closed _ _ _ (Finset.subset_univ _) a (Finset.mem_univ a)
        ⟨b, hb, cutIn_edge_iff.mpr ⟨e, hbX⟩⟩
  -- A latent step of the cut graph inside `S₀` is a latent step inside the lift of `A`,
  -- and conversely.
  have hstep₁ : ∀ a b, latInRel (DoCalculus.cutIn G.toPearlDAG X) G.pearlLatents S₀ a b →
      latInRel G.toPearlDAG G.pearlLatents (G.pearlLift A) a b := by
    rintro a b ⟨ha, hb, hl⟩
    rcases hl with ⟨hal, hcut⟩ | ⟨hbl, hcut⟩
    · obtain ⟨e, hbX⟩ := cutIn_edge_iff.mp hcut
      have hbA : SWIGNode.random b ∈ A := (hA b).mpr ⟨hb, hbX, G.observed_of_edge e⟩
      exact ⟨(mem_pearlLift G).mpr (Or.inr ⟨hal, b, hbA, e⟩),
        (mem_pearlLift G).mpr (Or.inl hbA), Or.inl ⟨hal, e⟩⟩
    · obtain ⟨e, haX⟩ := cutIn_edge_iff.mp hcut
      have haA : SWIGNode.random a ∈ A := (hA a).mpr ⟨ha, haX, G.observed_of_edge e⟩
      exact ⟨(mem_pearlLift G).mpr (Or.inl haA),
        (mem_pearlLift G).mpr (Or.inr ⟨hbl, a, haA, e⟩), Or.inr ⟨hbl, e⟩⟩
  have hstep₂ : ∀ a b, latInRel G.toPearlDAG G.pearlLatents (G.pearlLift A) a b →
      latInRel (DoCalculus.cutIn G.toPearlDAG X) G.pearlLatents S₀ a b := by
    rintro a b ⟨ha, hb, hl⟩
    rcases hl with ⟨hal, e⟩ | ⟨hbl, e⟩
    · have hbl' : b ∉ G.pearlLatents := fun h => G.pearlLatents_root b h a e
      obtain ⟨hbS, hbX, _⟩ :=
        (hA b).mp ((G.mem_pearlLift_of_notMem_pearlLatents hbl').mp hb)
      exact ⟨hS₀closed a b e hbX hbS, hbS, Or.inl ⟨hal, cutIn_edge_iff.mpr ⟨e, hbX⟩⟩⟩
    · have hal' : a ∉ G.pearlLatents := fun h => G.pearlLatents_root a h b e
      obtain ⟨haS, haX, _⟩ :=
        (hA a).mp ((G.mem_pearlLift_of_notMem_pearlLatents hal').mp ha)
      exact ⟨haS, hS₀closed b a e haX haS, Or.inr ⟨hbl, cutIn_edge_iff.mpr ⟨e, haX⟩⟩⟩
  have hsingle : ({SWIGNode.random y} : Finset (SWIGNode N)) ⊆ A :=
    Finset.singleton_subset_iff.mpr hyA
  have hyAi : SWIGNode.random y ∈ (G.induce A).observed :=
    Finset.mem_inter.mpr ⟨hyA, hAo hyA⟩
  rw [← G.ccIn_pearlLift hG hAo hsingle (Finset.mem_singleton_self _)
    (fun c hc => by rw [Finset.mem_singleton.mp hc]; exact bidirectedReachable.refl hyAi)]
  ext n
  rw [mem_ccIn_iff _ _ (Finset.singleton_subset_iff.mpr hyS),
    mem_ccIn_iff _ _ (G.pearlLift_mono hsingle)]
  have hyL : y ∈ G.pearlLift A := (mem_pearlLift G).mpr (Or.inl hyA)
  constructor
  · rintro ⟨c, hc, h⟩
    rw [Finset.mem_singleton.mp hc] at h
    exact ⟨y, (mem_pearlLift G).mpr (Or.inl (Finset.mem_singleton_self _)),
      reflTransGen_of_imp hstep₁ h⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨y, Finset.mem_singleton_self y, reflTransGen_of_imp hstep₂ ?_⟩
    rcases (mem_pearlLift G).mp hc with hcy | ⟨hcl, b, hb, e⟩
    · rw [SWIGNode.random.inj (Finset.mem_singleton.mp hcy)] at h
      exact h
    · rw [SWIGNode.random.inj (Finset.mem_singleton.mp hb)] at e
      have hcA : c ∈ G.pearlLift A := (mem_pearlLift G).mpr (Or.inr ⟨hcl, y, hyA, e⟩)
      exact Relation.ReflTransGen.head ⟨hyL, hcA, Or.inr ⟨hcl, e⟩⟩ h

end Causalean.Graph.SWIGGraph
