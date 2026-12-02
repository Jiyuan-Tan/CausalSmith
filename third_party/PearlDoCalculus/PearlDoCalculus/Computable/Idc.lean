/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Computable.DSep
public import PearlDoCalculus.Idc.Complete
-- The `#guard` runs at the end evaluate code at compile time; in a module that needs
-- `meta` imports of what they use.
meta import Mathlib.Data.Finset.Insert
meta import Mathlib.Data.Finset.Empty
meta import PearlDoCalculus.Identification.Bow
meta import PearlDoCalculus.IdAlgo

/-!
# The IDC check, computed

`Idc.idcCheck` is `noncomputable`: its rounds of moves filter by `Idc.Movable`, a
d-separation statement, with classical decidability (`Idc/Check`). With d-separation
decidable by the Bayes-ball search (`Computable/DSep`), the same rounds compute. This file
defines them again with the computed instance, `moveRoundC`, `movedSetC` and `idcCheckC`,
and proves that the check is the same function (`idcCheckC_eq`): the two filters differ
only in the decidability instance. So every result about `Idc.idcCheck` holds for
`idcCheckC`; the completeness theorem and the triangle are restated as examples
(`idcCheckC_iff`, `idcCheckC_triangle`).

`IdAlgo.idCheck` computes already: the `#guard` lines at the end run it, and `idcCheckC`,
on the graphs `IdAlgo.idG` and `Identification.Bow.bowG` over `Fin 5` and `Fin 3` (more
examples, proved by `decide`, are in `Examples/Computable`).

**Main results.** `Computable.decMovable`, `Computable.moveRoundC`,
`Computable.movedSetC`, `Computable.idcCheckC`, `Computable.idcCheckC_eq`,
`Computable.idcCheckC_iff`, `Computable.idcCheckC_triangle`.
-/

@[expose] public section

open PearlDoCalculus DAG DoCalculus DoCalc Identification Idc

namespace Computable

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A single move of IDC is decidable, by the d-separation search. -/
instance decMovable (G : DAG V) (X Y M W' : Finset V) : DecidablePred (Movable G X Y M W') :=
  fun w => inferInstanceAs (Decidable (w ∈ W' ∧
    SetSound.DSeparatedSet (cutOut (cutIn G (X ∪ M)) {w}) ((X ∪ M) ∪ (W' \ {w})) Y {w}))

/-- **One round, computed**: `Idc.moveRound` with the computed instance. -/
def moveRoundC (G : DAG V) (X Y W M : Finset V) : Finset V :=
  M ∪ (W \ M).filter (fun w => Movable G X Y M (W \ M) w)

/-- **The moved set, computed.** -/
def movedSetC (G : DAG V) (X Y W : Finset V) : Finset V :=
  (moveRoundC G X Y W)^[W.card] ∅

/-- **The IDC check, computed.** -/
def idcCheckC (G : DAG V) (U X Y W : Finset V) : Bool :=
  IdAlgo.idCheck G U (X ∪ movedSetC G X Y W) (Y ∪ (W \ movedSetC G X Y W))

/-- The computed round is the round of `Idc/Check`. -/
theorem moveRoundC_eq (G : DAG V) (X Y W : Finset V) :
    moveRoundC G X Y W = moveRound G X Y W := by
  funext M
  ext v
  simp only [moveRoundC, moveRound, Finset.mem_union, Finset.mem_filter]

/-- The computed moved set is the moved set of `Idc/Check`. -/
theorem movedSetC_eq (G : DAG V) (X Y W : Finset V) : movedSetC G X Y W = movedSet G X Y W := by
  rw [movedSetC, movedSet, moveRoundC_eq]

/-- **The computed IDC check is the IDC check.** -/
theorem idcCheckC_eq (G : DAG V) (U X Y W : Finset V) :
    idcCheckC G U X Y W = idcCheck G U X Y W := by
  rw [idcCheckC, idcCheck, movedSetC_eq]

/-- **Completeness of IDC, for the computed check** (`Idc.idcCheck_iff`). -/
theorem idcCheckC_iff (G : DAG V) (U X Y W : Finset V) (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hWO : W ⊆ Uᶜ)
    (hYX : Disjoint Y X) (hYW : Disjoint Y W) (hXW : Disjoint X W) :
    idcCheckC G U X Y W = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], IdentifiableCond G α Uᶜ X Y ∅ W := by
  rw [idcCheckC_eq]
  exact idcCheck_iff G U X Y W hroot hXO hY hWO hYX hYW hXW

/-- **The triangle of IDC, for the computed check** (`Idc.idc_triangle`). -/
theorem idcCheckC_triangle (G : DAG V) (U X Y W : Finset V)
    (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hWO : W ⊆ Uᶜ)
    (hYX : Disjoint Y X) (hYW : Disjoint Y W) (hXW : Disjoint X W) :
    List.TFAE [idcCheckC G U X Y W = true,
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], IdentifiableCond G α Uᶜ X Y ∅ W,
      ∃ e : Expr V, e.DoFree ∧ e.vars ⊆ Uᶜ ∧ Derives G U (.prob Y W X) e] := by
  rw [idcCheckC_eq]
  exact idc_triangle G U X Y W hroot hXO hY hWO hYX hYW hXW

/-! ## Runs on concrete graphs -/

#guard IdAlgo.idCheck IdAlgo.idG {0, 1} {2} {4} = true
#guard IdAlgo.idCheck Bow.bowG {0} {1} {2} = false
#guard idcCheckC IdAlgo.idG {0, 1} {2} {4} ∅ = true
#guard idcCheckC Bow.bowG {0} {1} {2} ∅ = false

end Computable
