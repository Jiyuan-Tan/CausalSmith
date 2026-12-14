/-
Copyright (c) 2026 Johan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan, Claude
-/

module

public import Causalean.Graph.SWIG
public import PearlDoCalculus.DAG

/-! # Standard SWIG graphs as PearlDoCalculus graphs

The completeness of `idAlgorithm` is transferred from the vendored PearlDoCalculus
library, whose ID check `IdAlgo.idCheck G U X Y` runs on a plain directed acyclic graph
`G : PearlDoCalculus.DAG N` with a set `U` of latent vertices. This file translates a
standard Causalean SWIG graph (one with no fixed nodes) into that form.

**The translation.** The vertices are the base variables `N`. There is an edge `a → b`
exactly when the SWIG graph has an edge between the random copies of `a` and `b`
(`toPearlDAG`). The latent set is every variable whose random copy is not observed
(`pearlLatents`): the unobserved random nodes, and also the random nodes that are
neither observed nor unobserved. The rank that PearlDoCalculus requires for acyclicity is
the number of strict ancestors (`DAG.ancestorRank`), which grows along every edge.

**Latents are roots.** `pearlLatents_root` says that no edge of `toPearlDAG` enters a
latent vertex. This is the root hypothesis of `Hedge.idCheck_iff`. It holds for every
SWIG graph: each endpoint of an edge is classified, and every child of a classified node is
observed. The unclassified random nodes are therefore isolated latent roots; they never
lie on a path, so their side of the partition does not matter to either check, and putting
them on the latent side makes the observed vertices of the translation exactly the
observed nodes of the SWIG graph (`compl_pearlLatents`).

**Standard graphs.** In a standard graph every fixed-form node is isolated, so every edge
joins two random nodes (`exists_random_of_edge`), and directed paths of the SWIG graph
between random nodes are exactly the paths of the translation
(`isAncestor_random_iff`). An edge out of a latent vertex starts at an unobserved node
(`unobserved_of_edge_of_mem_pearlLatents`), so the latent edges of the translation are the
confounding edges of the SWIG graph.

## Main definitions and results

* `SWIGNode.randomIndex`, `SWIGGraph.toPearlDAG`, `SWIGGraph.pearlLatents`
* `SWIGGraph.pearlLatents_root`, `SWIGGraph.compl_pearlLatents`
* `SWIGGraph.exists_random_of_edge`, `SWIGGraph.isAncestor_random_iff`
-/

@[expose] public section

namespace Causalean.Graph

variable {N : Type*} [DecidableEq N] [Fintype N]

namespace SWIGNode

/-- For [a set of nodes of a single-world intervention graph](hyp:S), [its random index
set](goal) is the set of base variables whose random copy lies in that node set.

Fixed-form nodes of `S` are ignored. On a set of random nodes, taking the image under
`SWIGNode.random` recovers the set (`SWIGGraph.image_randomIndex`). -/
def randomIndex (S : Finset (SWIGNode N)) : Finset N :=
  Finset.univ.filter (fun n => SWIGNode.random n ∈ S)

/-- A base variable lies in the random index set of a node set exactly when its random
copy lies in the node set. -/
@[simp] theorem mem_randomIndex {S : Finset (SWIGNode N)} {n : N} :
    n ∈ randomIndex S ↔ SWIGNode.random n ∈ S := by
  simp [randomIndex]

end SWIGNode

namespace SWIGGraph

/-- For [a single-world intervention graph](hyp:G), [its PearlDoCalculus graph](goal) has
the base variables as vertices and an edge from one variable to another exactly when the
SWIG graph has an edge from the random copy of the first to the random copy of the second;
the rank of a variable, which must grow along every edge, is the number of strict
ancestors of its random copy.

The rank is the computable `DAG.ancestorRank`, so the translated graph can be run through
PearlDoCalculus's executable `IdAlgo.idCheck`. -/
def toPearlDAG (G : SWIGGraph N) : PearlDoCalculus.DAG N where
  edge a b := G.dag.edge (SWIGNode.random a) (SWIGNode.random b)
  decEdge a b := G.dag.decEdge (SWIGNode.random a) (SWIGNode.random b)
  rank a := G.dag.ancestorRank (SWIGNode.random a)
  rank_strict_mono _ _ h := G.dag.ancestorRank_lt_of_edge h

/-- An edge of the translated graph is an edge between random copies in the SWIG graph. -/
@[simp] theorem toPearlDAG_edge (G : SWIGGraph N) (a b : N) :
    G.toPearlDAG.edge a b ↔ G.dag.edge (SWIGNode.random a) (SWIGNode.random b) :=
  Iff.rfl

/-- For [a single-world intervention graph](hyp:G), [its PearlDoCalculus latent set](goal)
is the set of base variables whose random copy is not observed: the unobserved random
nodes together with the unclassified ones. -/
def pearlLatents (G : SWIGGraph N) : Finset N :=
  Finset.univ.filter (fun n => SWIGNode.random n ∉ G.observed)

/-- A base variable is latent in the translation exactly when its random copy is not
observed. -/
@[simp] theorem mem_pearlLatents (G : SWIGGraph N) {n : N} :
    n ∈ G.pearlLatents ↔ SWIGNode.random n ∉ G.observed := by
  simp [pearlLatents]

/-- For [a single-world intervention graph](hyp:G), [the observed vertices of the
translation](goal), the complement of the latent set, are the base variables whose random
copy is observed. -/
theorem compl_pearlLatents (G : SWIGGraph N) :
    G.pearlLatentsᶜ = SWIGNode.randomIndex G.observed := by
  ext n
  simp

/-- For [a single-world intervention graph](hyp:G) and [an edge of it](hyp:h),
[the head of the edge is an observed node](goal).

Both endpoints of an edge are classified, and every child of a classified node is
observed. -/
theorem observed_of_edge (G : SWIGGraph N) {u v : SWIGNode N} (h : G.dag.edge u v) :
    v ∈ G.observed := by
  have hu := (G.dag_edges_classified u v h).1
  have hu' : u ∈ G.unobserved ∪ G.fixed ∪ G.observed := by
    simp only [Finset.mem_union] at hu ⊢
    tauto
  exact G.all_children_in_observed u hu' (G.dag.mem_children.mpr h)

/-- **Latents are roots.** For [a single-world intervention graph](hyp:G),
[no edge of its PearlDoCalculus graph enters a latent vertex](goal).

This is the root hypothesis of `Hedge.idCheck_iff`. It needs no standardness: the head of
every edge of a SWIG graph is observed (`observed_of_edge`). -/
theorem pearlLatents_root (G : SWIGGraph N) :
    ∀ u ∈ G.pearlLatents, ∀ w, ¬ G.toPearlDAG.edge w u := by
  intro u hu w h
  exact (G.mem_pearlLatents.mp hu) (G.observed_of_edge h)

/-- For [a standard single-world intervention graph](hyp:G,hG) and [an edge between two of
its nodes](hyp:h), [both endpoints are random copies of base variables](goal).

In a standard graph no node is fixed, so every fixed-form node is isolated
(`fixed_outside_fixed_isolated`). -/
theorem exists_random_of_edge (G : SWIGGraph N) (hG : G.isStandard)
    {u v : SWIGNode N} (h : G.dag.edge u v) :
    ∃ a b : N, u = SWIGNode.random a ∧ v = SWIGNode.random b := by
  have hfree : ∀ n : N, SWIGNode.fixed n ∉ G.fixed := by
    intro n hn
    rw [show G.fixed = ∅ from hG] at hn
    exact Finset.notMem_empty _ hn
  cases u with
  | fixed n =>
    have hc := (G.fixed_outside_fixed_isolated n (hfree n)).2
    have hv : v ∈ G.dag.children (SWIGNode.fixed n) := G.dag.mem_children.mpr h
    rw [hc] at hv
    exact absurd hv (Finset.notMem_empty v)
  | random a =>
    cases v with
    | fixed n =>
      have hp := (G.fixed_outside_fixed_isolated n (hfree n)).1
      have hu : SWIGNode.random a ∈ G.dag.parents (SWIGNode.fixed n) :=
        G.dag.mem_parents.mpr h
      rw [hp] at hu
      exact absurd hu (Finset.notMem_empty _)
    | random b => exact ⟨a, b, rfl, rfl⟩

/-- For [a standard single-world intervention graph](hyp:G,hG) and [two base
variables](hyp:a,b), [the random copy of the first is an ancestor of the random copy of the
second in the SWIG graph exactly when the first reaches the second by a directed path of
the PearlDoCalculus graph](goal). -/
theorem isAncestor_random_iff (G : SWIGGraph N) (hG : G.isStandard) (a b : N) :
    G.dag.isAncestor (SWIGNode.random a) (SWIGNode.random b) ↔
      Relation.TransGen G.toPearlDAG.edge a b := by
  constructor
  · intro h
    -- Generalize the target, then walk the path backwards.
    suffices key : ∀ v, G.dag.isAncestor (SWIGNode.random a) v →
        ∀ c, v = SWIGNode.random c → Relation.TransGen G.toPearlDAG.edge a c from
      key _ h b rfl
    intro v hv
    induction hv with
    | edge e =>
      intro c hc
      subst hc
      exact Relation.TransGen.single e
    | @trans w _ _ e ih =>
      intro c hc
      subst hc
      obtain ⟨d, _, rfl, _⟩ := G.exists_random_of_edge hG e
      exact (ih d rfl).tail e
  · intro h
    induction h with
    | single e => exact DAG.isAncestor.edge e
    | tail _ e ih => exact DAG.isAncestor.trans ih e

/-- For [a standard single-world intervention graph](hyp:G,hG), [a base variable that is
latent in the translation](hyp:hu), and [an edge of the SWIG graph out of its random
copy](hyp:h), [that random copy is an unobserved node](goal).

So the latent edges of the translation are the confounding edges of the SWIG graph: a
random node that is neither observed nor unobserved has no edges. -/
theorem unobserved_of_edge_of_mem_pearlLatents (G : SWIGGraph N) (hG : G.isStandard)
    {u : N} {v : SWIGNode N} (hu : u ∈ G.pearlLatents)
    (h : G.dag.edge (SWIGNode.random u) v) : SWIGNode.random u ∈ G.unobserved := by
  have hcl := (G.dag_edges_classified _ _ h).1
  rw [show G.fixed = ∅ from hG, Finset.empty_union, Finset.mem_union] at hcl
  rcases hcl with hobs | hunobs
  · exact absurd hobs (G.mem_pearlLatents.mp hu)
  · exact hunobs

/-- For [a single-world intervention graph](hyp:G) and [a set of its observed
nodes](hyp:hS), [the random copies of the random index set of that node set are the node
set itself](goal). -/
theorem image_randomIndex (G : SWIGGraph N) {S : Finset (SWIGNode N)}
    (hS : S ⊆ G.observed) :
    (SWIGNode.randomIndex S).image SWIGNode.random = S := by
  ext v
  constructor
  · intro hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    exact SWIGNode.mem_randomIndex.mp hn
  · intro hv
    obtain ⟨n, rfl⟩ := G.observed_is_random v (hS hv)
    exact Finset.mem_image.mpr ⟨n, SWIGNode.mem_randomIndex.mpr hv, rfl⟩

end SWIGGraph

end Causalean.Graph
