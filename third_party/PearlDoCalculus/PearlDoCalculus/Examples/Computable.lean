/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Computable.Idc

/-!
# The computed checks on three graphs

`IdAlgo.idCheck` and `Computable.idcCheckC` compute, so `decide` evaluates them on small
graphs, and by the soundness and completeness theorems each answer is a statement about
identifiability (`docs/design-computable.md`, step 3). The latent variables come first, as
roots, and `rank v = v`.

* **The bow** `Identification.Bow.bowG`: `u = 0`, `x = 1`, `y = 2`, with `u → x`, `u → y`,
  `x → y`. The ID check says no for `P(y | do x)`, and so does the IDC check with nothing
  conditioned on; with `Hedge.idCheck_iff` the effect is not identifiable for some value
  types (`bow_not_identifiable`).
* **The front door** `fdG`: `u = 0`, `x = 1`, `m = 2`, `y = 3`, with `u → x`, `u → y`,
  `x → m → y`. The two conditions of the front-door criterion and the open back-door path
  `x ← u → y` are decided by `decide` with the instances of `Computable/DSep`. The ID check
  says yes for `P(y | do x)`. The IDC check says yes for `P(y | do x, m)`, where `m` moves
  into the intervention, and for `P(y | do m, x)`, where `x` stays but `P(y, x | do m)` is
  identifiable; `fd_identifiableCond` turns the first into identifiability.
* **Example C** of `notes/tails-gap.md`, with `y → z` as in
  `verification/idc_checks.py`, section 3 (`exC`): `u = 0`, `u2 = 1`, `u4 = 2`, `x = 3`,
  `r = 4`, `y = 5`, `w = 6`, `r2 = 7`, `z = 8`, with `x → w`, `r → w`, `w → r2`, `r2 → z`,
  `y → z`, and the latents `u: r ↔ r2`, `u2: w ↔ x`, `u4: x ↔ r2`. The ID check says no
  for `P(z | do x)` (the hedge of the note) and the IDC check says no for `P(y | do x, z)`
  (case 2 of the completeness of IDC: `z` cannot move and `P(z | do x)` has the hedge); by
  completeness neither is identifiable for all value types (`exC_not_identifiable`,
  `exC_not_identifiableCond`).

Each check takes a few seconds of `decide` at most; on Example C the kernel needs a larger
`maxRecDepth`.
-/

@[expose] public section

open PearlDoCalculus DAG DoCalculus Identification Idc Computable

namespace Examples.Computable

/-! ## The bow -/

/-- The ID check says no on the bow. -/
theorem bow_idCheck : IdAlgo.idCheck Bow.bowG {0} {1} {2} = false := by decide

/-- The IDC check with nothing conditioned on says no on the bow, as the ID check does. -/
theorem bow_idcCheck : idcCheckC Bow.bowG {0} {1} {2} ∅ = false := by decide

/-- By completeness, the effect on the bow is not identifiable for some value types. -/
theorem bow_not_identifiable :
    ¬ ∀ (α : Fin 3 → Type) [∀ v, Nonempty (α v)], Identifiable Bow.bowG α {0}ᶜ {1} {2} := by
  rw [← Hedge.idCheck_iff Bow.bowG {0} {1} {2} (by decide) (by decide) (by decide)
    (by decide), bow_idCheck]
  decide

/-! ## The front door -/

/-- The front-door graph: `u → x`, `u → y`, `x → m → y`, with `u = 0`, `x = 1`, `m = 2`,
`y = 3`. -/
def fdG : DAG (Fin 4) where
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)
  decEdge := fun u v => inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)))
  rank v := v.val
  rank_strict_mono := by decide

/-- The first condition of the front-door criterion: no back-door path from `x` to `m`,
that is, `x ⊥ m` once the edges out of `x` are removed. -/
theorem fd_no_backdoor_xm : SetSound.DSeparatedSet (cutOut fdG {1}) ∅ {1} {2} := by decide

/-- The second condition: `x` blocks every back-door path from `m` to `y`. -/
theorem fd_backdoor_my_blocked : SetSound.DSeparatedSet (cutOut fdG {2}) {1} {2} {3} := by
  decide

/-- The back-door path `x ← u → y` is open, so the back-door formula with `∅` fails. -/
theorem fd_backdoor_xy_open : ¬ SetSound.DSeparatedSet (cutOut fdG {1}) ∅ {1} {3} := by
  decide

/-- The ID check says yes for `P(y | do x)` on the front-door graph. -/
theorem fd_idCheck : IdAlgo.idCheck fdG {0} {1} {3} = true := by decide

/-- `m` moves into the intervention, so the IDC check says yes for `P(y | do x, m)`. -/
theorem fd_moved : movedSetC fdG {1} {3} {2} = {2} := by decide

/-- The IDC check says yes for `P(y | do x, m)`. -/
theorem fd_idcCheck : idcCheckC fdG {0} {1} {3} {2} = true := by decide

/-- `x` does not move from `P(y | do m, x)` (the path `x ← u → y`) … -/
theorem fd_not_moved : movedSetC fdG {2} {3} {1} = ∅ := by decide

/-- … but the IDC check still says yes: `P(y, x | do m)` is identifiable. -/
theorem fd_idcCheck' : idcCheckC fdG {0} {2} {3} {1} = true := by decide

/-- By soundness, `P(y | do x, m)` is identifiable on the front-door graph. -/
theorem fd_identifiableCond (α : Fin 4 → Type*) :
    IdentifiableCond fdG α {0}ᶜ {1} {3} ∅ {2} :=
  idcCheck_sound fdG {0} {1} {3} {2} (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (idcCheckC_eq fdG {0} {1} {3} {2} ▸ fd_idcCheck) α

/-! ## Example C of `notes/tails-gap.md`, with `y → z` -/

/-- The edges of Example C with `y → z`: `x → w`, `r → w`, `w → r2`, `r2 → z`, `y → z`, and
the latents `u: r ↔ r2`, `u2: w ↔ x`, `u4: x ↔ r2`. -/
def exCEdge (u v : Fin 9) : Prop :=
  (u = 0 ∧ v = 4) ∨ (u = 0 ∧ v = 7) ∨ (u = 1 ∧ v = 6) ∨ (u = 1 ∧ v = 3) ∨
  (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 7) ∨ (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 6) ∨
  (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 8) ∨ (u = 5 ∧ v = 8)

instance : DecidableRel exCEdge := fun u v => by unfold exCEdge; infer_instance

/-- Example C with `y → z`: `u = 0`, `u2 = 1`, `u4 = 2`, `x = 3`, `r = 4`, `y = 5`, `w = 6`,
`r2 = 7`, `z = 8`. -/
def exC : DAG (Fin 9) where
  edge := exCEdge
  decEdge := inferInstance
  rank v := v.val
  rank_strict_mono := by decide

set_option maxRecDepth 100000 in
/-- The ID check says no for `P(z | do x)`: the hedge of `notes/tails-gap.md`. -/
theorem exC_idCheck : IdAlgo.idCheck exC {0, 1, 2} {3} {8} = false := by decide

set_option maxRecDepth 100000 in
/-- `z` cannot move into the intervention of `P(y | do x, z)`. -/
theorem exC_not_moved : movedSetC exC {3} {5} {8} = ∅ := by decide

set_option maxRecDepth 100000 in
/-- The IDC check says no for `P(y | do x, z)`. -/
theorem exC_idcCheck : idcCheckC exC {0, 1, 2} {3} {5} {8} = false := by decide

set_option maxRecDepth 100000 in
/-- By completeness, `P(z | do x)` is not identifiable for some value types. -/
theorem exC_not_identifiable :
    ¬ ∀ (α : Fin 9 → Type) [∀ v, Nonempty (α v)], Identifiable exC α {0, 1, 2}ᶜ {3} {8} := by
  rw [← Hedge.idCheck_iff exC {0, 1, 2} {3} {8} (by decide) (by decide) (by decide)
    (by decide), exC_idCheck]
  decide

set_option maxRecDepth 100000 in
/-- By the completeness of IDC, `P(y | do x, z)` is not identifiable for some value
types. -/
theorem exC_not_identifiableCond :
    ¬ ∀ (α : Fin 9 → Type) [∀ v, Nonempty (α v)],
      IdentifiableCond exC α {0, 1, 2}ᶜ {3} {5} ∅ {8} := by
  rw [← idcCheckC_iff exC {0, 1, 2} {3} {5} {8} (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), exC_idcCheck]
  decide

end Examples.Computable
