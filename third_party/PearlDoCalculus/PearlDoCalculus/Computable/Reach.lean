/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.IdAlgo

/-!
# Reachability in a finite type, computed

The searches of the computable checks (`docs/design-computable.md`) are all of one kind:
the set of states that a decidable step relation `r` reaches from a finite set `A` of
start states, in a finite type of states. `reachSet r A` computes it by iterating one step
`A ↦ A ∪ {t | ∃ s ∈ A, r s t}` as many times as there are states. By `IdAlgo.iter_fix`
the iteration then stands still, so the result is closed under `r`; it contains `A`, and
every element is reached from `A`. That is the whole proof of `mem_reachSet`:
`t ∈ reachSet r A` exactly when some `s ∈ A` reaches `t` in the reflexive-transitive
closure of `r`.

As a first use, `ancSet G Z` is the set of ancestors of `Z` in a DAG, computed by the
search along reversed edges (`mem_ancSet`).

**Main results.** `Computable.reachSet`, `Computable.mem_reachSet`, `Computable.ancSet`,
`Computable.mem_ancSet`.
-/

@[expose] public section

open PearlDoCalculus DAG

namespace Computable

section Reach

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- One step of the search: add every state that one step of `r` reaches from `A`. -/
def reachStep (r : α → α → Prop) [DecidableRel r] (A : Finset α) : Finset α :=
  A ∪ Finset.univ.filter (fun t => ∃ s ∈ A, r s t)

/-- **The states that `r` reaches from `A`**: one step per state of `α`. -/
def reachSet (r : α → α → Prop) [DecidableRel r] (A : Finset α) : Finset α :=
  (reachStep r)^[(Finset.univ : Finset α).card] A

variable (r : α → α → Prop) [DecidableRel r]

/-- `reachSet r A` contains `A`. -/
lemma subset_reachSet (A : Finset α) : A ⊆ reachSet r A :=
  Function.id_le_iterate_of_id_le (f := reachStep r) (fun _ => Finset.subset_union_left) _ A

/-- `reachSet r A` is closed under `r`. -/
lemma reachSet_closed (A : Finset α) {s t : α} (hs : s ∈ reachSet r A) (h : r s t) :
    t ∈ reachSet r A := by
  have hfix : reachStep r (reachSet r A) = reachSet r A :=
    IdAlgo.iter_fix Finset.univ (reachStep r) (fun _ => Finset.subset_union_left)
      (fun _ _ => Finset.subset_univ _) A (Finset.subset_univ A)
  rw [← hfix]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, s, hs, h⟩)

/-- **The search is correct**: `t ∈ reachSet r A` exactly when some `s ∈ A` reaches `t`. -/
theorem mem_reachSet (A : Finset α) (t : α) :
    t ∈ reachSet r A ↔ ∃ s ∈ A, Relation.ReflTransGen r s t := by
  constructor
  · have key : ∀ k, ∀ t ∈ (reachStep r)^[k] A, ∃ s ∈ A, Relation.ReflTransGen r s t := by
      intro k
      induction k with
      | zero => exact fun t ht => ⟨t, ht, Relation.ReflTransGen.refl⟩
      | succ k ih =>
        intro t ht
        rw [Function.iterate_succ_apply'] at ht
        rcases Finset.mem_union.mp ht with ht | ht
        · exact ih t ht
        · obtain ⟨-, s', hs', hst⟩ := Finset.mem_filter.mp ht
          obtain ⟨s, hs, hss'⟩ := ih s' hs'
          exact ⟨s, hs, hss'.tail hst⟩
    exact key _ t
  · rintro ⟨s, hs, hst⟩
    induction hst with
    | refl => exact subset_reachSet r A hs
    | tail _ h ih => exact reachSet_closed r A ih h

end Reach

/-! ## Ancestors, computed -/

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **The ancestors of `Z`** in `G` (every vertex of `Z` included), computed by the search
along reversed edges. -/
def ancSet (G : DAG V) (Z : Finset V) : Finset V :=
  reachSet (fun a b => G.edge b a) Z

/-- `v ∈ ancSet G Z` exactly when `v` reaches a vertex of `Z`. -/
theorem mem_ancSet (G : DAG V) (Z : Finset V) (v : V) :
    v ∈ ancSet G Z ↔ ∃ z ∈ Z, G.Reaches v z := by
  rw [ancSet, mem_reachSet]
  exact exists_congr fun z => and_congr_right fun _ =>
    ⟨fun h => Relation.ReflTransGen.swap _ _ h, fun h => Relation.ReflTransGen.swap _ _ h⟩

end Computable
