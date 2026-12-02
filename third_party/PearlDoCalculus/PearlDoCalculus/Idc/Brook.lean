/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import Mathlib.Data.ENNReal.Operations
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Brook's lemma in block form

Case 2 of the completeness of IDC (`docs/design-idc.md`, "Part B, step 3", step 3) needs a
node `W0` of `W` and a change of the coordinates of `W0` that no kernel reads, at which the
two hedge models give different ratios `P(W = w) / P(W = w')`. This file proves the fact
from which that node is found: if two positive laws on a finite product have the same
ratios for every change of one block, they agree on every fiber of the remaining
coordinates (Brook's lemma), and if the fibers also have the same mass, the laws are
equal.

Each block `i` carries a map `r i : β i → γ i`, its *read* part. A change of one block
keeps the read part; in the application the read part is the hedge coordinate that a
kernel reads, and the rest of the block is free.

**How the proof goes.**

1. *One block at a time* (`cross_chain`). If `p t · q t' = q t · p t'` for every pair that
   differs in one block and agrees on its read part, the same holds for every pair with
   the same read parts in every block: change the blocks one at a time (induction on the
   set of blocks where the pair differs). Two steps `t ~ t''`, `t'' ~ t'` combine to
   `t ~ t'` after cancelling the positive and finite `p t'' · q t''`.
2. *Equal laws* (`eq_of_cross`). Sum the equation over the fiber of `t`: `p t · Q = q t · P`
   with `P`, `Q` the masses of the fiber. If they are equal, they are positive (the fiber
   contains `t`) and finite, so `p t = q t`.

**Main results.** `Idc.cross_trans`, `Idc.cross_chain`, `Idc.eq_of_cross`.
-/

@[expose] public section

open scoped ENNReal

namespace Idc

/-- **Cross ratios compose.** If `p t · q t'' = q t · p t''` and
`p t'' · q t' = q t'' · p t'`, with `p t''` and `q t''` positive and finite, then
`p t · q t' = q t · p t'`. -/
theorem cross_trans {a b c d e f : ℝ≥0∞} (hc : c ≠ 0) (hd : d ≠ 0) (hc' : c ≠ ⊤) (hd' : d ≠ ⊤)
    (h1 : a * d = b * c) (h2 : c * f = d * e) : a * f = b * e := by
  have h : (a * f) * (c * d) = (b * e) * (c * d) := by
    calc (a * f) * (c * d) = (a * d) * (c * f) := by ring
      _ = (b * c) * (d * e) := by rw [h1, h2]
      _ = (b * e) * (c * d) := by ring
  exact (ENNReal.mul_left_inj (mul_ne_zero hc hd) (ENNReal.mul_ne_top hc' hd')).mp h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} {γ : ι → Type*}

/-- **Brook's lemma, one block at a time.** Let `p` and `q` be positive and finite on the
product `∀ i, β i`. If their cross ratios agree for every change of one block that keeps
its read part `r i`, they agree for every pair with the same read parts in all blocks. -/
theorem cross_chain (p q : (∀ i, β i) → ℝ≥0∞) (hp : ∀ t, p t ≠ 0) (hq : ∀ t, q t ≠ 0)
    (hp' : ∀ t, p t ≠ ⊤) (hq' : ∀ t, q t ≠ ⊤) (r : ∀ i, β i → γ i)
    (h : ∀ i (t : ∀ i, β i) (y : β i), r i y = r i (t i) →
      p t * q (Function.update t i y) = q t * p (Function.update t i y))
    (t t' : ∀ i, β i) (ht : ∀ i, r i (t' i) = r i (t i)) :
    p t * q t' = q t * p t' := by
  suffices key : ∀ (s : Finset ι) (t' : ∀ i, β i), (∀ i ∉ s, t' i = t i) →
      (∀ i, r i (t' i) = r i (t i)) → p t * q t' = q t * p t' from
    key Finset.univ t' (fun i hi => absurd (Finset.mem_univ i) hi) ht
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro t' h0 _
    have : t' = t := funext fun i => h0 i (Finset.notMem_empty i)
    rw [this, mul_comm]
  | insert j s hjs ih =>
    intro t' hout hr
    set t'' : ∀ i, β i := Function.update t' j (t j) with ht''
    have h1 : p t * q t'' = q t * p t'' := by
      refine ih t'' (fun i hi => ?_) (fun i => ?_)
      · by_cases hij : i = j
        · subst hij
          rw [ht'', Function.update_self]
        · rw [ht'', Function.update_of_ne hij]
          exact hout i (fun h => by
            rcases Finset.mem_insert.mp h with h | h
            · exact hij h
            · exact hi h)
      · by_cases hij : i = j
        · subst hij
          rw [ht'', Function.update_self]
        · rw [ht'', Function.update_of_ne hij]
          exact hr i
    have ht' : Function.update t'' j (t' j) = t' := by
      funext i
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
      · rw [Function.update_of_ne hij, ht'', Function.update_of_ne hij]
    have h2 : p t'' * q t' = q t'' * p t' := by
      have e := h j t'' (t' j) (by
        rw [ht'', Function.update_self]
        exact hr j)
      rwa [ht'] at e
    exact cross_trans (hp t'') (hq t'') (hp' t'') (hq' t'') h1 h2

variable [∀ i, Fintype (β i)] [∀ i, DecidableEq (γ i)]

/-- The mass of the fiber of `t`: the sum of `p` over all `t'` with the same read parts. -/
noncomputable def fiberMass (p : (∀ i, β i) → ℝ≥0∞) (r : ∀ i, β i → γ i) (t : ∀ i, β i) :
    ℝ≥0∞ :=
  ∑ t' : (∀ i, β i), if ∀ i, r i (t' i) = r i (t i) then p t' else 0

/-- **Brook's lemma: equal laws.** If the cross ratios of `p` and `q` agree for every change
of one block that keeps its read part, and every fiber of the read parts has the same
finite mass under `p` and `q`, then `p = q`. -/
theorem eq_of_cross (p q : (∀ i, β i) → ℝ≥0∞) (hp : ∀ t, p t ≠ 0) (hq : ∀ t, q t ≠ 0)
    (hp' : ∀ t, p t ≠ ⊤) (hq' : ∀ t, q t ≠ ⊤) (r : ∀ i, β i → γ i)
    (h : ∀ i (t : ∀ i, β i) (y : β i), r i y = r i (t i) →
      p t * q (Function.update t i y) = q t * p (Function.update t i y))
    (hfib : ∀ t, fiberMass p r t = fiberMass q r t) (hfin : ∀ t, fiberMass p r t ≠ ⊤) :
    p = q := by
  funext t
  have hsum : p t * fiberMass q r t = q t * fiberMass p r t := by
    unfold fiberMass
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    split_ifs with ht
    · exact cross_chain p q hp hq hp' hq' r h t t' ht
    · rw [mul_zero, mul_zero]
  have hpos : fiberMass p r t ≠ 0 := by
    unfold fiberMass
    intro h0
    have := (Finset.sum_eq_zero_iff.mp h0) t (Finset.mem_univ t)
    rw [if_pos (fun _ => rfl)] at this
    exact hp t this
  rw [hfib t] at hsum hpos
  have hf : fiberMass q r t ≠ ⊤ := hfib t ▸ hfin t
  exact (ENNReal.mul_left_inj hpos hf).mp hsum

end Idc
