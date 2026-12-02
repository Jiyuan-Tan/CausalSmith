/-
Copyright (c) 2026 Johan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan, Claude
-/

module

public import PearlDoCalculus.IdAlgo

/-! # Closures and fuel in PearlDoCalculus's ID check

PearlDoCalculus computes the two closures of its ID check, `IdAlgo.ancIn` (ancestors
inside a set `T`) and `IdAlgo.ccIn` (closure under latent edges inside `T`), by iterating
one step `|T|` times. To compare them with Causalean's checker, which uses ancestor sets
and breadth-first c-components, this file states what the iterations compute, as paths:

* `mem_ancIn_iff`: a vertex is in `ancIn G T C` exactly when it reaches `C` by a directed
  path with every vertex in `T`;
* `mem_ccIn_iff`: a vertex is in `ccIn G U T C` exactly when `C` reaches it by latent steps
  with every vertex in `T`.

Both are proved from the library's own facts: the iterates stay inside the path-defined
set (`Finset.iterate_subset`), and the computed set contains `C` and is closed
(`anc_sup`, `anc_closed`, `cc_sup`, `cc_closed`).

**Fuel.** `IdAlgo.identifyN` recurses on a strictly smaller set at each step: the new set
`ccIn G U A C` lies inside `A = ancIn G T C`, and the step is taken only when `A ≠ T`. So
any two fuels above `|T|` give the same answer (`identifyN_eq_of_card_lt`), and in
particular every fuel of at least `|V| + 1` gives the answer of `IdAlgo.identifyTop`
(`identifyN_ccIn_univ_eq_identifyTop`).

## Main results

* `ancInRel`, `latInRel`, `mem_ancIn_iff`, `mem_ccIn_iff`
* `identifyN_eq_of_card_lt`, `identifyN_ccIn_univ_eq_identifyTop`
-/

@[expose] public section

namespace Causalean.SCM.ID.Completeness

open PearlDoCalculus IdAlgo Identification.CFactor

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- For [a PearlDoCalculus graph](hyp:G), [a vertex set](hyp:T) and [two vertices](hyp:a,b),
[the edge relation inside the set](goal) holds exactly when both vertices lie in the set and
the graph has an edge from the first to the second. -/
def ancInRel (G : PearlDoCalculus.DAG V) (T : Finset V) (a b : V) : Prop :=
  a ∈ T ∧ b ∈ T ∧ G.edge a b

/-- For [a PearlDoCalculus graph](hyp:G), [a latent set](hyp:U), [a vertex set](hyp:T) and
[two vertices](hyp:a,b), [the latent-step relation inside the set](goal) holds exactly when
both vertices lie in the set and are joined by an edge whose tail is latent, in either
direction. -/
def latInRel (G : PearlDoCalculus.DAG V) (U T : Finset V) (a b : V) : Prop :=
  a ∈ T ∧ b ∈ T ∧ latStep G U a b

/-- For [a PearlDoCalculus graph](hyp:G), [a vertex set](hyp:T), [a target set inside
it](hyp:C,hCT) and [a vertex](hyp:v), [the vertex lies in the computed ancestor closure of
the target inside the set exactly when it reaches some target vertex by a possibly empty
directed path all of whose vertices lie in the set](goal). -/
theorem mem_ancIn_iff (G : PearlDoCalculus.DAG V) {T C : Finset V} (hCT : C ⊆ T) (v : V) :
    v ∈ ancIn G T C ↔ ∃ c ∈ C, Relation.ReflTransGen (ancInRel G T) v c := by
  classical
  constructor
  · intro hv
    let S : Finset V := T.filter (fun w => ∃ c ∈ C, Relation.ReflTransGen (ancInRel G T) w c)
    have hsub : ancIn G T C ⊆ S := by
      refine Finset.iterate_subset S (ancStep G T) ?_ C ?_ T.card
      · intro A hA w hw
        rcases Finset.mem_union.mp hw with h | h
        · exact hA h
        · obtain ⟨hwT, a, haA, e⟩ := Finset.mem_filter.mp h
          obtain ⟨haT, c, hc, hac⟩ := Finset.mem_filter.mp (hA haA)
          exact Finset.mem_filter.mpr
            ⟨hwT, c, hc, Relation.ReflTransGen.head ⟨hwT, haT, e⟩ hac⟩
      · intro c hc
        exact Finset.mem_filter.mpr ⟨hCT hc, c, hc, Relation.ReflTransGen.refl⟩
    exact (Finset.mem_filter.mp (hsub hv)).2
  · rintro ⟨c, hc, h⟩
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact anc_sup G T C hc
    | head e _ ih => exact anc_closed G T C hCT _ e.1 ⟨_, ih, e.2.2⟩

/-- For [a PearlDoCalculus graph](hyp:G), [a latent set](hyp:U), [a vertex set](hyp:T),
[a seed set inside it](hyp:C,hCT) and [a vertex](hyp:v), [the vertex lies in the computed
latent closure of the seed inside the set exactly when some seed vertex reaches it by a
possibly empty chain of latent steps all of whose vertices lie in the set](goal). -/
theorem mem_ccIn_iff (G : PearlDoCalculus.DAG V) (U : Finset V) {T C : Finset V}
    (hCT : C ⊆ T) (v : V) :
    v ∈ ccIn G U T C ↔ ∃ c ∈ C, Relation.ReflTransGen (latInRel G U T) c v := by
  classical
  constructor
  · intro hv
    let S : Finset V := T.filter (fun w => ∃ c ∈ C, Relation.ReflTransGen (latInRel G U T) c w)
    have hsub : ccIn G U T C ⊆ S := by
      refine Finset.iterate_subset S (ccStep G U T) ?_ C ?_ T.card
      · intro A hA w hw
        rcases Finset.mem_union.mp hw with h | h
        · exact hA h
        · obtain ⟨hwT, b, hbA, hrel⟩ := Finset.mem_filter.mp h
          obtain ⟨hbT, c, hc, hcb⟩ := Finset.mem_filter.mp (hA hbA)
          exact Finset.mem_filter.mpr ⟨hwT, c, hc, hcb.tail ⟨hbT, hwT, hrel⟩⟩
      · intro c hc
        exact Finset.mem_filter.mpr ⟨hCT hc, c, hc, Relation.ReflTransGen.refl⟩
    exact (Finset.mem_filter.mp (hsub hv)).2
  · rintro ⟨c, hc, h⟩
    induction h with
    | refl => exact cc_sup G U T C hc
    | tail _ e ih => exact cc_closed G U T C hCT _ e.2.1 ⟨_, ih, e.2.2⟩

/-- **Fuel stability of IDENTIFY.** For [a PearlDoCalculus graph](hyp:G), [a latent
set](hyp:U), [two fuel amounts](hyp:n,m), [a containing set](hyp:T) and [a target set
inside it](hyp:C,hCT), when [both fuels exceed the size of the containing set](hyp:hn,hm),
[IDENTIFY gives the same answer with either fuel](goal).

Each recursive call of `identifyN` is on `ccIn G U A C ⊆ A ⊊ T`, so the recursion depth is
at most `|T|`. -/
theorem identifyN_eq_of_card_lt (G : PearlDoCalculus.DAG V) (U : Finset V) :
    ∀ (n m : ℕ) (T C : Finset V), C ⊆ T → T.card < n → T.card < m →
      identifyN G U n T C = identifyN G U m T C := by
  intro n
  induction n with
  | zero => intro m T C _ hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro m T C hCT hn hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    simp only [identifyN]
    by_cases h1 : ancIn G T C = C
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : ancIn G T C = T
      · rw [if_pos h2, if_pos h2]
      · rw [if_neg h2, if_neg h2]
        have hAT : ancIn G T C ⊆ T := ancIn_subset G T C hCT
        have hAlt : (ancIn G T C).card < T.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAT, h2⟩)
        have hT'A : ccIn G U (ancIn G T C) C ⊆ ancIn G T C :=
          ccIn_subset G U _ C (anc_sup G T C)
        have hle := Finset.card_le_card hT'A
        exact ih m _ C (cc_sup G U _ C) (by omega) (by omega)

/-- For [a PearlDoCalculus graph](hyp:G), [a latent set](hyp:U), [a target set](hyp:D) and
[a fuel amount](hyp:n) that is [at least the number of vertices plus one](hyp:hn),
[IDENTIFY started from the latent closure of the target in the whole graph gives the answer
of `identifyTop`](goal). -/
theorem identifyN_ccIn_univ_eq_identifyTop (G : PearlDoCalculus.DAG V) (U D : Finset V)
    (n : ℕ) (hn : Fintype.card V + 1 ≤ n) :
    identifyN G U n (ccIn G U Finset.univ D) D = identifyTop G U D := by
  unfold identifyTop
  have hcard : (ccIn G U Finset.univ D).card ≤ Fintype.card V := Finset.card_le_univ _
  exact identifyN_eq_of_card_lt G U n _ _ D (cc_sup G U _ D) (by omega) (by omega)

end Causalean.SCM.ID.Completeness
