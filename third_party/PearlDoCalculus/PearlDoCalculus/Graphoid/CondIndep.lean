/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Util.Assignment

/-!
# Conditional independence for an arbitrary joint law

`CausalModel.CondIndep M X Y Z` speaks about the joint law `M.fullJoint` of a causal
model. Nothing in its definition uses the model beyond that law, so this file states
conditional independence for any distribution on full assignments,
`P : PMF (Assignment univ)` (`docs/design-graphoid.md`):

  `P(X ∪ Y ∪ Z) · P(Z) = P(X ∪ Z) · P(Y ∪ Z)` at every assignment of `X ∪ Y ∪ Z`,

with `marg P S`, the image of `P` under restriction to `S`, in place of `M.marginal S`.
`CausalModel.CondIndep M X Y Z` is the special case `P = M.fullJoint`, by definition
(`condIndep_fullJoint`).

**The mass form.** The proofs of the graphoid axioms (`Graphoid/Axioms`,
`Graphoid/Intersection`) compare marginals on sets that are written in several ways,
such as `X ∪ (Y ∪ W) ∪ Z` and `X ∪ Y ∪ (Z ∪ W)`, whose assignments have different types.
To avoid casts they work with one full assignment `ω` and the mass of its restriction,
`mass P S ω`, which depends on `S` only as a `Finset`. A law on full assignments makes
every value type nonempty, so every assignment on a subset is a restriction, and
conditional independence is an equation between masses (`condIndep_iff_mass`).

Three facts about `mass` carry all the proofs: a larger set has a smaller mass
(`mass_mono`), the mass on `S` depends only on the values on `S` (`mass_congr`), and
summing over the values `u` of a set `W` disjoint from `S` removes `W`:
`∑' u, mass P (S ∪ W) (upd ω W u) = mass P S ω` (`mass_sum`), where `upd ω W u` is `ω`
with its values on `W` replaced by `u`.

**Main definitions and results.** `Graphoid.marg`, `Graphoid.CondIndep`,
`Graphoid.condIndep_fullJoint`, `Graphoid.mass`, `Graphoid.condIndep_iff_mass`,
`Graphoid.upd`, `Graphoid.mass_mono`, `Graphoid.mass_congr`, `Graphoid.mass_sum`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel Classical
open scoped ENNReal

namespace Graphoid

variable {V : Type*} [Fintype V] {α : V → Type*}

/-! ## Marginals and masses -/

/-- The marginal of a joint law `P` on a set `S`: the image of `P` under restriction. -/
noncomputable def marg (P : PMF (Assignment (α := α) (Finset.univ : Finset V)))
    (S : Finset V) : PMF (Assignment (α := α) S) :=
  P.map (Assignment.restrict (Finset.subset_univ S))

variable (P : PMF (Assignment (α := α) (Finset.univ : Finset V)))

/-- The mass that `P` gives to the values of the full assignment `ω` on `S`. -/
noncomputable def mass (S : Finset V) (ω : Assignment (α := α) (Finset.univ : Finset V)) :
    ℝ≥0∞ :=
  marg P S (ω.restrict (Finset.subset_univ S))

/-- A joint law makes every value type nonempty. -/
lemma nonempty_of_law (P : PMF (Assignment (α := α) (Finset.univ : Finset V))) (v : V) :
    Nonempty (α v) := by
  obtain ⟨ω, -⟩ := P.support_nonempty
  exact ⟨ω ⟨v, Finset.mem_univ v⟩⟩

/-- `ω` and `ω'` agree on `S`. -/
def Agree (S : Finset V) (ω ω' : Assignment (α := α) (Finset.univ : Finset V)) : Prop :=
  ∀ v ∈ S, ω ⟨v, Finset.mem_univ v⟩ = ω' ⟨v, Finset.mem_univ v⟩

/-- Two full assignments have the same restriction to `S` exactly when they agree on
`S`. -/
lemma restrict_eq_iff {S : Finset V} {ω ω' : Assignment (α := α) (Finset.univ : Finset V)} :
    ω.restrict (Finset.subset_univ S) = ω'.restrict (Finset.subset_univ S) ↔ Agree S ω ω' := by
  constructor
  · intro h v hv
    exact congrFun h ⟨v, hv⟩
  · intro h
    funext w
    exact h w.1 w.2

/-- The mass as a sum over the full assignments that agree with `ω` on `S`. -/
lemma mass_eq_tsum (S : Finset V) (ω : Assignment (α := α) (Finset.univ : Finset V)) :
    mass P S ω = ∑' ω', if Agree S ω ω' then P ω' else 0 := by
  unfold mass marg
  rw [PMF.map_apply]
  refine tsum_congr fun ω' => ?_
  by_cases h : Agree S ω ω'
  · rw [if_pos (restrict_eq_iff.mpr h), if_pos h]
  · rw [if_neg (mt restrict_eq_iff.mp h), if_neg h]

/-- **A larger set has a smaller mass.** -/
lemma mass_mono {S T : Finset V} (h : S ⊆ T) (ω : Assignment (α := α) (Finset.univ : Finset V)) :
    mass P T ω ≤ mass P S ω := by
  rw [mass_eq_tsum, mass_eq_tsum]
  refine ENNReal.tsum_le_tsum fun ω' => ?_
  by_cases hT : Agree T ω ω'
  · rw [if_pos hT, if_pos (show Agree S ω ω' from fun v hv => hT v (h hv))]
  · rw [if_neg hT]
    exact bot_le

/-- A mass is finite. -/
lemma mass_ne_top (S : Finset V) (ω : Assignment (α := α) (Finset.univ : Finset V)) :
    mass P S ω ≠ ⊤ :=
  PMF.apply_ne_top _ _

/-- A mass is zero when the mass of a subset is zero. -/
lemma mass_eq_zero_of_subset {S T : Finset V} (h : S ⊆ T)
    {ω : Assignment (α := α) (Finset.univ : Finset V)} (h0 : mass P S ω = 0) :
    mass P T ω = 0 :=
  le_antisymm (h0 ▸ mass_mono P h ω) bot_le

/-- **The mass on `S` depends only on the values on `S`.** -/
lemma mass_congr {S : Finset V} {ω ω' : Assignment (α := α) (Finset.univ : Finset V)}
    (h : Agree S ω ω') : mass P S ω = mass P S ω' := by
  unfold mass
  rw [restrict_eq_iff.mpr h]

/-! ## Conditional independence -/

variable [DecidableEq V]

/-- **Conditional independence** of `X` and `Y` given `Z` in a joint law `P`, stated
multiplicatively, `P(X ∪ Y ∪ Z) · P(Z) = P(X ∪ Z) · P(Y ∪ Z)`, as
`CausalModel.CondIndep`. -/
def CondIndep (P : PMF (Assignment (α := α) (Finset.univ : Finset V)))
    (X Y Z : Finset V) : Prop :=
  ∀ w : Assignment (α := α) (X ∪ Y ∪ Z),
    marg P (X ∪ Y ∪ Z) w * marg P Z (w.restrict (subset_union3_right X Y Z))
      = marg P (X ∪ Z) (w.restrict (subset_union3_left_right X Y Z))
        * marg P (Y ∪ Z) (w.restrict (subset_union3_mid_right X Y Z))

/-- **The causal-model version is the special case** of the joint law of the model. -/
theorem condIndep_fullJoint {G : DAG V} (M : G.CausalModel α) (X Y Z : Finset V) :
    M.CondIndep X Y Z ↔ CondIndep M.fullJoint X Y Z :=
  Iff.rfl

/-- **Conditional independence in the mass form**, at every full assignment. -/
theorem condIndep_iff_mass {X Y Z : Finset V} :
    CondIndep P X Y Z ↔ ∀ ω, mass P (X ∪ Y ∪ Z) ω * mass P Z ω =
      mass P (X ∪ Z) ω * mass P (Y ∪ Z) ω := by
  have : ∀ v, Nonempty (α v) := nonempty_of_law P
  constructor
  · intro h ω
    exact h (ω.restrict (Finset.subset_univ _))
  · intro h w
    obtain ⟨ω, rfl⟩ := Assignment.restrict_surjective (Finset.subset_univ (X ∪ Y ∪ Z)) w
    exact h ω

/-! ## Summing over the values of a set -/

/-- `ω` with its values on `W` replaced by `u`. -/
def upd (ω : Assignment (α := α) (Finset.univ : Finset V)) (W : Finset V)
    (u : Assignment (α := α) W) : Assignment (α := α) (Finset.univ : Finset V) :=
  fun v => if h : v.1 ∈ W then u ⟨v.1, h⟩ else ω v

/-- Outside `W`, `upd ω W u` agrees with `ω`. -/
lemma agree_upd {S W : Finset V} (hSW : Disjoint S W)
    (ω : Assignment (α := α) (Finset.univ : Finset V)) (u : Assignment (α := α) W) :
    Agree S ω (upd ω W u) := by
  intro v hv
  simp only [upd, dif_neg (Finset.disjoint_left.mp hSW hv)]

/-- Updating `ω` on a set `W` disjoint from `S` does not change the mass on `S`. -/
lemma mass_upd {S W : Finset V} (hSW : Disjoint S W)
    (ω : Assignment (α := α) (Finset.univ : Finset V)) (u : Assignment (α := α) W) :
    mass P S (upd ω W u) = mass P S ω :=
  (mass_congr P (agree_upd hSW ω u)).symm

/-- `ω'` agrees with `upd ω W u` on `S ∪ W` exactly when it agrees with `ω` on `S` and
has the values `u` on `W`. -/
lemma agree_union_upd_iff {S W : Finset V} (hSW : Disjoint S W)
    {ω ω' : Assignment (α := α) (Finset.univ : Finset V)} {u : Assignment (α := α) W} :
    Agree (S ∪ W) (upd ω W u) ω' ↔ Agree S ω ω' ∧ u = ω'.restrict (Finset.subset_univ W) := by
  constructor
  · intro h
    refine ⟨fun v hv => ?_, ?_⟩
    · have := h v (Finset.mem_union_left W hv)
      rwa [upd, dif_neg (Finset.disjoint_left.mp hSW hv)] at this
    · funext w
      have := h w.1 (Finset.mem_union_right S w.2)
      rw [upd, dif_pos w.2] at this
      exact this
  · rintro ⟨h, rfl⟩ v hv
    by_cases hW : v ∈ W
    · simp only [upd, dif_pos hW, Assignment.restrict]
    · rw [upd, dif_neg hW]
      exact h v ((Finset.mem_union.mp hv).resolve_right hW)

/-- **Summing out a set.** For `W` disjoint from `S`, the masses on `S ∪ W` of the
updates of `ω` by all values `u` of `W` add up to the mass of `ω` on `S`. -/
theorem mass_sum {S W : Finset V} (hSW : Disjoint S W)
    (ω : Assignment (α := α) (Finset.univ : Finset V)) :
    ∑' u : Assignment (α := α) W, mass P (S ∪ W) (upd ω W u) = mass P S ω := by
  simp_rw [mass_eq_tsum]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun ω' => ?_
  rw [tsum_eq_single (ω'.restrict (Finset.subset_univ W))]
  · by_cases h : Agree S ω ω'
    · rw [if_pos ((agree_union_upd_iff hSW).mpr ⟨h, rfl⟩), if_pos h]
    · rw [if_neg (fun h' => h ((agree_union_upd_iff hSW).mp h').1), if_neg h]
  · intro u hu
    rw [if_neg (fun h' => hu ((agree_union_upd_iff hSW).mp h').2)]

end Graphoid
