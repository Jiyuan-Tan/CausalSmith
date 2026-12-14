/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Formula.Effect
public import PearlDoCalculus.Computable.Idc

/-!
# The identifying formula for `P(Y | do(X), W)`

This file computes the expression that `Idc.idcCheck_derives` shows to exist
(`docs/design-formula.md`, unit 2). The IDC check moves the conditioning variables that
rule 2 allows into the intervention. With the moved set `M = Computable.movedSetC G X Y W`
and `W' = W ∖ M`, the frame of `Idc.derives_frame` turns the conditional effect into the
ratio `Q / Σ_Y Q` with `Q = P(Y ∪ W' | do(X ∪ M))`, and the ID check identifies `Q`. So

  `idcFormula G U X Y W = e / Σ_Y e`, with `e = idFormula G U (X ∪ M) (Y ∪ W')`.

**The theorem** (`idcFormula_derives`). Under the hypotheses of `Idc.idcCheck_derives`,
with the computed check `Computable.idcCheckC`: if it says yes, then `P(Y | do(X), W)`
derives `idcFormula G U X Y W`, which has no `do` and only observed variables. The proof is
that of `idcCheck_derives`, with `Formula.idFormula_derives` in place of
`DoCalc.docalc_complete`, and `Computable.movedSetC_eq` to pass from the computed moved set
to `Idc.movedSet`.

**Main results.** `Formula.idcFormula`, `Formula.idcFormula_derives`.
-/

@[expose] public section

open PearlDoCalculus DAG DoCalculus DoCalc Idc Computable

namespace Formula

variable {V : Type*} [Fintype V] [LinearOrder V] [DecidableEq V]

/-- **The identifying formula for `P(Y | do(X), W)`**: `e / Σ_Y e`, where `e` is the
formula for `P(Y ∪ W' | do(X ∪ M))`, with `M` the moved set of IDC and `W' = W ∖ M`. -/
def idcFormula (G : DAG V) (U X Y W : Finset V) : Expr V :=
  .div (idFormula G U (X ∪ movedSetC G X Y W) (Y ∪ (W \ movedSetC G X Y W)))
    (.sum Y (idFormula G U (X ∪ movedSetC G X Y W) (Y ∪ (W \ movedSetC G X Y W))))

/-- **The computed formula is derivable.** With the latents as roots, `X`, `Y`, `W`
observed and pairwise disjoint: if the IDC check says yes, then `P(Y | do(X), W)` derives
`idcFormula G U X Y W`, an expression without `do` that mentions only observed
variables. -/
theorem idcFormula_derives (G : DAG V) (U X Y W : Finset V)
    (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hWO : W ⊆ Uᶜ)
    (hYX : Disjoint Y X) (hYW : Disjoint Y W) (hXW : Disjoint X W)
    (h : idcCheckC G U X Y W = true) :
    Derives G U (.prob Y W X) (idcFormula G U X Y W) ∧
      (idcFormula G U X Y W).DoFree ∧ (idcFormula G U X Y W).vars ⊆ Uᶜ := by
  unfold idcCheckC at h
  unfold idcFormula
  rw [movedSetC_eq] at h ⊢
  have hMW := movedSet_subset G X Y W
  have hX' : X ∪ movedSet G X Y W ⊆ Uᶜ := Finset.union_subset hXO (hMW.trans hWO)
  have hY' : Y ∪ (W \ movedSet G X Y W) ⊆ Uᶜ :=
    Finset.union_subset hY (Finset.sdiff_subset.trans hWO)
  have hXY' : ∀ y ∈ Y ∪ (W \ movedSet G X Y W), y ∉ X ∪ movedSet G X Y W := by
    intro y hy hyX
    simp only [Finset.mem_union, Finset.mem_sdiff] at hy hyX
    rcases hy with hyY | ⟨hyW, hyM⟩
    · rcases hyX with hyX | hyM
      · exact Finset.disjoint_left.mp hYX hyY hyX
      · exact Finset.disjoint_left.mp hYW hyY (hMW hyM)
    · rcases hyX with hyX | hyM'
      · exact Finset.disjoint_left.mp hXW hyX hyW
      · exact hyM hyM'
  -- the effect left by the check derives its computed formula
  obtain ⟨hd, hf, hv⟩ := idFormula_derives G U _ _ hroot hX' hY' hXY' h
  exact ⟨Derives.trans (derives_frame hXO hWO hYX hYW hXW) (Derives.div hd (Derives.sum Y hd)),
    ⟨hf, hf⟩, Finset.union_subset hv (Finset.union_subset hY hv)⟩

end Formula
