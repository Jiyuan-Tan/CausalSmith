/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Graphoid.Axioms
public import Mathlib.Probability.Distributions.Uniform

/-!
# Intersection, under positivity

With the semi-graphoid axioms (`Graphoid/Axioms`), *intersection* makes conditional
independence a graphoid:

  `X ⊥ Y | Z ∪ W → X ⊥ W | Z ∪ Y → X ⊥ Y ∪ W | Z`

holds in every joint law that is positive on `X ∪ Y ∪ W ∪ Z`, for `W` disjoint from `X`,
`Y` and `Z` (`condIndep_intersection`). It fails without positivity: three equal fair
bits `x = y = w` satisfy both hypotheses (given either of the other two bits, `x` is
determined), but `x` and `{y, w}` are dependent (`intersection_fails_without_positivity`).

**How the proof goes.** Write `p(S)` for the mass of a full assignment `ω` on `S`. The two
hypotheses are `a · p(ZW) = p(XZW) · b` and `a · p(ZY) = p(XZY) · b` with the same
`a = p(XYWZ)` and `b = p(YWZ)`. Positivity gives `a ≠ 0`, so cancelling `a` gives
`p(ZW) · p(XZY) = p(ZY) · p(XZW)` at every `ω`. Summing over the values of `W`
(`mass_sum`) gives `p(Z) · p(XYZ) = p(YZ) · p(XZ)`, that is `X ⊥ Y | Z`, and contraction
with the second hypothesis gives `X ⊥ Y ∪ W | Z`.

**Main results.** `Graphoid.condIndep_intersection`, `Graphoid.equalBits`,
`Graphoid.equalBits_not_positive`, `Graphoid.intersection_fails_without_positivity`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel
open scoped ENNReal

namespace Graphoid

section Intersection

variable {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
  (P : PMF (Assignment (α := α) (Finset.univ : Finset V))) {X Y Z W : Finset V}

/-- **Intersection**: in a law that is positive on `X ∪ Y ∪ W ∪ Z`, for `W` disjoint from
the other sets, `X ⊥ Y | Z ∪ W` and `X ⊥ W | Z ∪ Y` give `X ⊥ Y ∪ W | Z`. -/
theorem condIndep_intersection (hXW : Disjoint X W) (hYW : Disjoint Y W) (hZW : Disjoint Z W)
    (hpos : ∀ a : Assignment (α := α) (X ∪ Y ∪ W ∪ Z), marg P (X ∪ Y ∪ W ∪ Z) a ≠ 0)
    (h1 : CondIndep P X Y (Z ∪ W)) (h2 : CondIndep P X W (Z ∪ Y)) :
    CondIndep P X (Y ∪ W) Z := by
  refine condIndep_contraction P ?_ h2
  rw [condIndep_iff_mass] at h1 h2 ⊢
  -- Cancelling the common factor `p(XYWZ)` of the two hypotheses.
  have key : ∀ ω, mass P (Z ∪ W) ω * mass P (X ∪ (Z ∪ Y)) ω =
      mass P (Z ∪ Y) ω * mass P (X ∪ (Z ∪ W)) ω := by
    intro ω
    have e1 : X ∪ Y ∪ (Z ∪ W) = X ∪ Y ∪ W ∪ Z := by ext; simp only [Finset.mem_union]; tauto
    have e2 : X ∪ W ∪ (Z ∪ Y) = X ∪ Y ∪ W ∪ Z := by ext; simp only [Finset.mem_union]; tauto
    have e3 : W ∪ (Z ∪ Y) = Y ∪ (Z ∪ W) := by ext; simp only [Finset.mem_union]; tauto
    have k1 := h1 ω
    have k2 := h2 ω
    rw [e1] at k1
    rw [e2, e3] at k2
    have ha : mass P (X ∪ Y ∪ W ∪ Z) ω ≠ 0 := hpos _
    refine (ENNReal.mul_right_inj ha (mass_ne_top P _ ω)).mp ?_
    calc mass P (X ∪ Y ∪ W ∪ Z) ω * (mass P (Z ∪ W) ω * mass P (X ∪ (Z ∪ Y)) ω)
        = (mass P (X ∪ Y ∪ W ∪ Z) ω * mass P (Z ∪ W) ω) * mass P (X ∪ (Z ∪ Y)) ω := by ring
      _ = (mass P (X ∪ Y ∪ W ∪ Z) ω * mass P (Z ∪ Y) ω) * mass P (X ∪ (Z ∪ W)) ω := by
        rw [k1, k2]; ring
      _ = mass P (X ∪ Y ∪ W ∪ Z) ω * (mass P (Z ∪ Y) ω * mass P (X ∪ (Z ∪ W)) ω) := by ring
  -- Summing `key` over the values of `W` gives `X ⊥ Y | Z`.
  intro ω
  have e1 : X ∪ (Z ∪ Y) = X ∪ Y ∪ Z := by ext; simp only [Finset.mem_union]; tauto
  have e2 : Z ∪ Y = Y ∪ Z := Finset.union_comm Z Y
  have e3 : X ∪ (Z ∪ W) = X ∪ Z ∪ W := by ext; simp only [Finset.mem_union]; tauto
  have hd1 : Disjoint (X ∪ (Z ∪ Y)) W :=
    Finset.disjoint_union_left.mpr ⟨hXW, Finset.disjoint_union_left.mpr ⟨hZW, hYW⟩⟩
  have hd2 : Disjoint (Z ∪ Y) W := Finset.disjoint_union_left.mpr ⟨hZW, hYW⟩
  have hd3 : Disjoint (X ∪ Z) W := Finset.disjoint_union_left.mpr ⟨hXW, hZW⟩
  have hsum : mass P Z ω * mass P (X ∪ (Z ∪ Y)) ω = mass P (Z ∪ Y) ω * mass P (X ∪ Z) ω :=
    calc mass P Z ω * mass P (X ∪ (Z ∪ Y)) ω
        = ∑' u, mass P (Z ∪ W) (upd ω W u) * mass P (X ∪ (Z ∪ Y)) (upd ω W u) := by
          simp_rw [mass_upd P hd1]
          rw [ENNReal.tsum_mul_right, mass_sum P hZW]
      _ = ∑' u, mass P (Z ∪ Y) (upd ω W u) * mass P (X ∪ (Z ∪ W)) (upd ω W u) :=
          tsum_congr fun u => key _
      _ = mass P (Z ∪ Y) ω * mass P (X ∪ Z) ω := by
          simp_rw [mass_upd P hd2, e3]
          rw [ENNReal.tsum_mul_left, mass_sum P hd3]
  rw [e1, e2] at hsum
  rw [mul_comm (mass P (X ∪ Y ∪ Z) ω), hsum, mul_comm]

end Intersection

/-! ## Without positivity, intersection fails -/

section Counterexample

/-- Three equal fair bits: the law on `Fin 3 → Bool` that puts mass `1/2` on each of the
two constant assignments. -/
noncomputable def equalBits :
    PMF (Assignment (α := fun _ : Fin 3 => Bool) (Finset.univ : Finset (Fin 3))) :=
  (PMF.uniformOfFintype Bool).map (fun b _ => b)

/-- The mass of `ω` on `S` under `equalBits`: `1/2` for each bit value that `ω` takes at
every vertex of `S`. -/
lemma mass_equalBits (S : Finset (Fin 3))
    (ω : Assignment (α := fun _ : Fin 3 => Bool) (Finset.univ : Finset (Fin 3))) :
    mass equalBits S ω =
      (if ∀ v ∈ S, ω ⟨v, Finset.mem_univ v⟩ = true then 2⁻¹ else 0) +
      (if ∀ v ∈ S, ω ⟨v, Finset.mem_univ v⟩ = false then 2⁻¹ else 0) := by
  classical
  unfold mass marg equalBits
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    Function.comp_apply]
  congr 1
  · by_cases h : ∀ v ∈ S, ω ⟨v, Finset.mem_univ v⟩ = true
    · rw [if_pos ((restrict_eq_iff (S := S) (ω := ω) (ω' := fun _ => true)).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((restrict_eq_iff (S := S) (ω := ω) (ω' := fun _ => true)).mp h')), if_neg h]
  · by_cases h : ∀ v ∈ S, ω ⟨v, Finset.mem_univ v⟩ = false
    · rw [if_pos ((restrict_eq_iff (S := S) (ω := ω) (ω' := fun _ => false)).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((restrict_eq_iff (S := S) (ω := ω) (ω' := fun _ => false)).mp h')), if_neg h]

/-- `equalBits` is not positive on `{0, 1, 2}`, the set `X ∪ Y ∪ W ∪ Z` of
`intersection_fails_without_positivity`: the assignment `(false, true, false)` has mass
zero. -/
theorem equalBits_not_positive :
    ¬ ∀ a : Assignment (α := fun _ : Fin 3 => Bool) ({0} ∪ {1} ∪ {2} ∪ ∅),
      marg equalBits ({0} ∪ {1} ∪ {2} ∪ ∅) a ≠ 0 := by
  intro h
  apply h (Assignment.restrict (Finset.subset_univ _)
    (fun v => decide (v.1 = 1) : Assignment (α := fun _ : Fin 3 => Bool) Finset.univ))
  change mass equalBits _ _ = 0
  rw [mass_equalBits]
  simp

/-- **Intersection fails without positivity.** For the three equal bits, with `X = {0}`,
`Y = {1}`, `W = {2}` and `Z = ∅`: `X ⊥ Y | Z ∪ W` and `X ⊥ W | Z ∪ Y` hold, but
`X ⊥ Y ∪ W | Z` does not. -/
theorem intersection_fails_without_positivity :
    CondIndep equalBits {0} {1} (∅ ∪ {2}) ∧ CondIndep equalBits {0} {2} (∅ ∪ {1}) ∧
      ¬ CondIndep equalBits {0} ({1} ∪ {2}) ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [condIndep_iff_mass]
    intro ω
    simp only [mass_equalBits, Finset.mem_union, Finset.mem_singleton,
      Finset.notMem_empty, false_or, or_assoc, forall_eq_or_imp, forall_eq]
    cases h0 : ω ⟨0, Finset.mem_univ _⟩ <;> cases h1 : ω ⟨1, Finset.mem_univ _⟩ <;>
      cases h2 : ω ⟨2, Finset.mem_univ _⟩ <;> simp
  · rw [condIndep_iff_mass]
    intro ω
    simp only [mass_equalBits, Finset.mem_union, Finset.mem_singleton,
      Finset.notMem_empty, false_or, or_assoc, forall_eq_or_imp, forall_eq]
    cases h0 : ω ⟨0, Finset.mem_univ _⟩ <;> cases h1 : ω ⟨1, Finset.mem_univ _⟩ <;>
      cases h2 : ω ⟨2, Finset.mem_univ _⟩ <;> simp
  · rw [condIndep_iff_mass]
    intro h
    have := h (fun _ => false)
    simp only [mass_equalBits, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
      or_false, forall_eq_or_imp, forall_eq, Bool.false_eq_true,
      and_self, if_true, if_false, zero_add,
      IsEmpty.forall_iff, implies_true] at this
    rw [ENNReal.inv_two_add_inv_two] at this
    have h12 : (1 : ℝ≥0∞) = 2⁻¹ :=
      (ENNReal.mul_right_inj (a := 2⁻¹) (by norm_num) (by norm_num)).mp this
    exact (ne_of_lt (ENNReal.inv_lt_one.mpr (by norm_num : (1 : ℝ≥0∞) < 2))) h12.symm

end Counterexample

end Graphoid
