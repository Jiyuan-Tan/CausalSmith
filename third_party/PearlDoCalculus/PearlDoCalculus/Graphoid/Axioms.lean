/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Graphoid.CondIndep

/-!
# The semi-graphoid axioms for a joint law

Conditional independence in any joint law `P` (`Graphoid.CondIndep`) satisfies the four
semi-graphoid axioms of Pearl and Paz:

* *symmetry*: `X ⊥ Y | Z → Y ⊥ X | Z` (`condIndep_symm`);
* *decomposition*: `X ⊥ Y ∪ W | Z → X ⊥ Y | Z` (`condIndep_decomp`);
* *weak union*: `X ⊥ Y ∪ W | Z → X ⊥ Y | Z ∪ W` (`condIndep_weakUnion`);
* *contraction*: `X ⊥ Y | Z → X ⊥ W | Z ∪ Y → X ⊥ Y ∪ W | Z` (`condIndep_contraction`).

No positivity is assumed, and no value type has to be finite. Decomposition sums out the
values of `W` and needs `W` disjoint from `X`, `Y` and `Z`; weak union uses decomposition
for `Y` and needs `Y` disjoint from `X`, `W` and `Z`; symmetry and contraction need no
disjointness.

**How the proofs go.** In the mass form (`condIndep_iff_mass`) every statement is an
equation between masses `p(S) = mass P S ω` at one full assignment `ω`, so sets written in
different ways are rewritten as `Finset`s. Weak union and contraction multiply the goal by
a mass `p(Z)` or `p(Y ∪ Z)`, use the hypotheses, and cancel that mass when it is nonzero
(masses are never `⊤`); when it is zero, every mass on a larger set is zero too
(`mass_eq_zero_of_subset`), and both sides vanish.

**Main results.** `Graphoid.condIndep_symm`, `Graphoid.condIndep_decomp`,
`Graphoid.condIndep_weakUnion`, `Graphoid.condIndep_contraction`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel

namespace Graphoid

variable {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
  (P : PMF (Assignment (α := α) (Finset.univ : Finset V))) {X Y Z W : Finset V}

/-- **Symmetry.** -/
theorem condIndep_symm (h : CondIndep P X Y Z) : CondIndep P Y X Z := by
  rw [condIndep_iff_mass] at h ⊢
  intro ω
  have e : Y ∪ X ∪ Z = X ∪ Y ∪ Z := by ext; simp only [Finset.mem_union]; tauto
  rw [e, mul_comm (mass P (Y ∪ Z) ω)]
  exact h ω

/-- **Decomposition**: `X ⊥ Y ∪ W | Z → X ⊥ Y | Z`, for `W` disjoint from the other
sets. The equation at `ω` updated on `W` is summed over the values of `W`. -/
theorem condIndep_decomp (hXW : Disjoint X W) (hYW : Disjoint Y W) (hZW : Disjoint Z W)
    (h : CondIndep P X (Y ∪ W) Z) : CondIndep P X Y Z := by
  rw [condIndep_iff_mass] at h ⊢
  intro ω
  have e1 : X ∪ (Y ∪ W) ∪ Z = X ∪ Y ∪ Z ∪ W := by
    ext; simp only [Finset.mem_union]; tauto
  have e2 : Y ∪ W ∪ Z = Y ∪ Z ∪ W := by ext; simp only [Finset.mem_union]; tauto
  have hd1 : Disjoint (X ∪ Y ∪ Z) W :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hXW, hYW⟩, hZW⟩
  have hd2 : Disjoint (Y ∪ Z) W := Finset.disjoint_union_left.mpr ⟨hYW, hZW⟩
  have hd3 : Disjoint (X ∪ Z) W := Finset.disjoint_union_left.mpr ⟨hXW, hZW⟩
  calc mass P (X ∪ Y ∪ Z) ω * mass P Z ω
      = ∑' u, mass P (X ∪ Y ∪ Z ∪ W) (upd ω W u) * mass P Z (upd ω W u) := by
        simp_rw [mass_upd P hZW]
        rw [ENNReal.tsum_mul_right, mass_sum P hd1]
    _ = ∑' u, mass P (X ∪ Z) (upd ω W u) * mass P (Y ∪ Z ∪ W) (upd ω W u) := by
        refine tsum_congr fun u => ?_
        have := h (upd ω W u)
        rwa [e1, e2] at this
    _ = mass P (X ∪ Z) ω * mass P (Y ∪ Z) ω := by
        simp_rw [mass_upd P hd3]
        rw [ENNReal.tsum_mul_left, mass_sum P hd2]

/-- **Weak union**: `X ⊥ Y ∪ W | Z → X ⊥ Y | Z ∪ W`, for `Y` disjoint from the other
sets. -/
theorem condIndep_weakUnion (hXY : Disjoint X Y) (hWY : Disjoint W Y) (hZY : Disjoint Z Y)
    (h : CondIndep P X (Y ∪ W) Z) : CondIndep P X Y (Z ∪ W) := by
  have hW : CondIndep P X W Z :=
    condIndep_decomp P hXY hWY hZY (by rwa [Finset.union_comm W Y])
  rw [condIndep_iff_mass] at h hW ⊢
  intro ω
  have e1 : X ∪ Y ∪ (Z ∪ W) = X ∪ (Y ∪ W) ∪ Z := by
    ext; simp only [Finset.mem_union]; tauto
  have e2 : Z ∪ W = W ∪ Z := Finset.union_comm Z W
  have e3 : X ∪ (Z ∪ W) = X ∪ W ∪ Z := by ext; simp only [Finset.mem_union]; tauto
  have e4 : Y ∪ (Z ∪ W) = Y ∪ W ∪ Z := by ext; simp only [Finset.mem_union]; tauto
  rw [e1, e3, e4, e2]
  have h1 := h ω
  have h2 := hW ω
  by_cases hz : mass P Z ω = 0
  · rw [mass_eq_zero_of_subset P Finset.subset_union_right hz,
      mass_eq_zero_of_subset P (Finset.subset_union_right (s₁ := X ∪ W)) hz]
    simp
  · refine (ENNReal.mul_left_inj hz (mass_ne_top P Z ω)).mp ?_
    calc mass P (X ∪ (Y ∪ W) ∪ Z) ω * mass P (W ∪ Z) ω * mass P Z ω
        = (mass P (X ∪ (Y ∪ W) ∪ Z) ω * mass P Z ω) * mass P (W ∪ Z) ω := by ring
      _ = mass P (X ∪ Z) ω * mass P (Y ∪ W ∪ Z) ω * mass P (W ∪ Z) ω := by rw [h1]
      _ = (mass P (X ∪ W ∪ Z) ω * mass P Z ω) * mass P (Y ∪ W ∪ Z) ω := by rw [h2]; ring
      _ = mass P (X ∪ W ∪ Z) ω * mass P (Y ∪ W ∪ Z) ω * mass P Z ω := by ring

/-- **Contraction**: `X ⊥ Y | Z → X ⊥ W | Z ∪ Y → X ⊥ Y ∪ W | Z`. -/
theorem condIndep_contraction (h1 : CondIndep P X Y Z) (h2 : CondIndep P X W (Z ∪ Y)) :
    CondIndep P X (Y ∪ W) Z := by
  rw [condIndep_iff_mass] at h1 h2 ⊢
  intro ω
  have e1 : X ∪ W ∪ (Z ∪ Y) = X ∪ (Y ∪ W) ∪ Z := by
    ext; simp only [Finset.mem_union]; tauto
  have e2 : Z ∪ Y = Y ∪ Z := Finset.union_comm Z Y
  have e3 : X ∪ (Z ∪ Y) = X ∪ Y ∪ Z := by ext; simp only [Finset.mem_union]; tauto
  have e4 : W ∪ (Z ∪ Y) = Y ∪ W ∪ Z := by ext; simp only [Finset.mem_union]; tauto
  have k1 := h1 ω
  have k2 := h2 ω
  rw [e1, e3, e4, e2] at k2
  by_cases hyz : mass P (Y ∪ Z) ω = 0
  · have s1 : Y ∪ Z ⊆ X ∪ (Y ∪ W) ∪ Z := by
      intro v; simp only [Finset.mem_union]; tauto
    have s2 : Y ∪ Z ⊆ Y ∪ W ∪ Z := by intro v; simp only [Finset.mem_union]; tauto
    rw [mass_eq_zero_of_subset P s1 hyz, mass_eq_zero_of_subset P s2 hyz]
    simp
  · refine (ENNReal.mul_left_inj hyz (mass_ne_top P _ ω)).mp ?_
    calc mass P (X ∪ (Y ∪ W) ∪ Z) ω * mass P Z ω * mass P (Y ∪ Z) ω
        = (mass P (X ∪ (Y ∪ W) ∪ Z) ω * mass P (Y ∪ Z) ω) * mass P Z ω := by ring
      _ = (mass P (X ∪ Y ∪ Z) ω * mass P Z ω) * mass P (Y ∪ W ∪ Z) ω := by rw [k2]; ring
      _ = mass P (X ∪ Z) ω * mass P (Y ∪ W ∪ Z) ω * mass P (Y ∪ Z) ω := by rw [k1]; ring

end Graphoid
