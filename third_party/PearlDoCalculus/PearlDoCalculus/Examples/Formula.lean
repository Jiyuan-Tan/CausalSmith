/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Formula.Print
public import PearlDoCalculus.Examples.Computable

/-!
# The computed formula on the front-door and back-door graphs

`Formula.idFormula` computes an expression for `P(Y | do(X))` when the ID check says yes
(`docs/design-formula.md`, unit 5). On two graphs where the textbook formula is known, this
file checks that the computed expression has the value of that formula in every model with
a positive observed marginal.

* **The front door** `Examples.Computable.fdG`: `u = 0`, `x = 1`, `m = 2`, `y = 3`, with
  `u → x`, `u → y`, `x → m → y` and `U = {u}`. The textbook formula is
  `fdKnown = Σ_m P(m | x) · Σ_x P(y | x, m) · P(x)`, where the inner sum rebinds `x`.
* **The back door** `bdG`: `z = 0`, `x = 1`, `y = 2`, with `z → x`, `z → y`, `x → y` and no
  latents. The textbook formula is `bdKnown = Σ_z P(y | z, x) · P(z)`.

For each graph:

1. *The textbook formula is derivable* (`fd_derives_known`, `bd_derives_known`). The
   derivations are Pearl's, by hand: marginalization, the chain rule, and rules 2 and 3,
   with the side conditions by `decide`. Each rule 3 step removes all of `Z(∅) = Z`
   (`Adjustment.Z2_empty`).
2. *The computed formula* is written out (`fd_idFormula`, `bd_idFormula`, by `decide`).
   Printed with `Formula.render`, the front-door formula is
   `Σ_{m} ((Σ_{x'} ((P(x', m, y) / (Σ_{y'} P(x', m, y'))) · ((Σ_{m'} Σ_{y'} P(x', m', y')) /
   (Σ_{x''} Σ_{m'} Σ_{y'} P(x'', m', y'))) · 1)) · (Σ_∅ (((Σ_{y'} P(x, m, y')) /
   (Σ_{m'} Σ_{y'} P(x, m', y'))) · 1)) · 1)`: the first factor is
   `Σ_{x'} P(y | x', m) P(x')` and the second `P(m | x)`, both in Tian's c-factors.
3. **The computed expression evaluates to the textbook formula** (`fd_formula_eval`,
   `bd_formula_eval`): for every family of value types and every model on the graph with
   a positive observed marginal, `eval M (idFormula …) = eval M fdKnown` (resp.
   `bdKnown`). By soundness of derivations (`DoCalc.derives_sound`) both have the value of
   `P(y | do(x))` (`fd_formula_effect`, `bd_formula_effect`).
-/

@[expose] public section

open PearlDoCalculus DAG DoCalculus DoCalc Formula Examples.Computable

namespace Examples.FormulaExamples

/-! ## The front door -/

/-- The front-door formula `Σ_m P(m | x) · Σ_x P(y | x, m) · P(x)` on `fdG`. -/
def fdKnown : Expr (Fin 4) :=
  .sum {2} (.mul (.prob {2} {1} ∅) (.sum {1} (.mul (.prob {3} {1, 2} ∅) (.prob {1} ∅ ∅))))

/-- **Pearl's derivation of the front-door formula** in the do-calculus. -/
theorem fd_derives_known : Derives fdG {0} (Expr.query {3} {1}) fdKnown := by
  -- `P(y | do x) = Σ_m P(y | m, do x) · P(m | do x)`
  have s1 : Derives fdG {0} (Expr.query {3} {1}) (.sum {2} (.prob ({3} ∪ {2}) ∅ {1})) :=
    Derives.marg {3} ∅ {1} {2} (by decide)
  have s2 := Derives.chain (G := fdG) (U := {0}) {3} {2} ∅ {1}
  -- `P(y | m, do x) = P(y | do(x, m))` (rule 2: `y ⊥ m | x` in `G_{x̄ m̲}`)
  have s3 : Derives fdG {0} (.prob {3} ({2} ∪ ∅) {1}) (.prob {3} ∅ ({1} ∪ {2})) :=
    Derives.rule2 {1} {3} {2} ∅ (by decide) (by decide) (by decide) (by decide) (by decide)
  -- `P(y | do(m, x)) = P(y | do m)` (rule 3: `y ⊥ x | m` in `G_{m̄ x̄}`)
  have s4 : Derives fdG {0} (.prob {3} ∅ ({2} ∪ {1})) (.prob {3} ∅ {2}) := by
    refine Derives.rule3 {2} {3} {1} ∅ (by decide) (by decide) (by decide) (by decide) ?_
    rw [Adjustment.Z2_empty]
    decide
  -- `P(y | do m) = Σ_x P(y | x, do m) · P(x | do m)`
  have s5 : Derives fdG {0} (.prob {3} ∅ {2}) (.sum {1} (.prob ({3} ∪ {1}) ∅ {2})) :=
    Derives.marg {3} ∅ {2} {1} (by decide)
  have s6 := Derives.chain (G := fdG) (U := {0}) {3} {1} ∅ {2}
  -- `P(y | x, m) = P(y | x, do m)` (rule 2: `y ⊥ m | x` in `G_{m̲}`)
  have s7 : Derives fdG {0} (.prob {3} ({2} ∪ {1}) ∅) (.prob {3} {1} (∅ ∪ {2})) :=
    Derives.rule2 ∅ {3} {2} {1} (by decide) (by decide) (by decide) (by decide) (by decide)
  -- `P(x | do m) = P(x)` (rule 3: `x ⊥ m` in `G_{m̄}`)
  have s8 : Derives fdG {0} (.prob {1} ∅ (∅ ∪ {2})) (.prob {1} ∅ ∅) := by
    refine Derives.rule3 ∅ {1} {2} ∅ (by decide) (by decide) (by decide) (by decide) ?_
    rw [Adjustment.Z2_empty]
    decide
  -- `P(m | x) = P(m | do x)` (rule 2: `m ⊥ x` in `G_{x̲}`)
  have s9 : Derives fdG {0} (.prob {2} ({1} ∪ ∅) ∅) (.prob {2} ∅ (∅ ∪ {1})) :=
    Derives.rule2 ∅ {2} {1} ∅ (by decide) (by decide) (by decide) (by decide) (by decide)
  -- the inner sum `Σ_x P(y | x, m) · P(x)` from `P(y | m, do x)`
  have hA : Derives fdG {0} (.prob {3} ({2} ∪ ∅) {1})
      (.sum {1} (.mul (.prob {3} {1, 2} ∅) (.prob {1} ∅ ∅))) :=
    s3.trans <| (Derives.of_eq (by decide)).trans <| s4.trans <| s5.trans <| Derives.sum _ <|
      s6.trans <| Derives.mul
        ((Derives.of_eq (by decide)).trans <| s7.symm.trans <| Derives.of_eq (by decide))
        ((Derives.of_eq (by decide)).trans s8)
  -- `P(m | x)` from `P(m | do x)`
  have hB : Derives fdG {0} (.prob {2} ∅ {1}) (.prob {2} {1} ∅) :=
    (Derives.of_eq (by decide)).trans <| s9.symm.trans <| Derives.of_eq (by decide)
  exact s1.trans <| Derives.sum _ <| s2.trans <| (Derives.mul hA hB).trans (Derives.mul_comm _ _)

/-- **The computed front-door formula**, written out. -/
theorem fd_idFormula : idFormula fdG {0} {1} {3} =
    .sum {2} (.mul (.sum {1} (.mul (.div (.prob {1, 2, 3} ∅ ∅) (.sum {3} (.prob {1, 2, 3} ∅ ∅)))
      (.mul (.div (.sum {2} (.sum {3} (.prob {1, 2, 3} ∅ ∅)))
        (.sum {1} (.sum {2} (.sum {3} (.prob {1, 2, 3} ∅ ∅))))) .one)))
      (.mul (.sum ∅ (.mul (.div (.sum {3} (.prob {1, 2, 3} ∅ ∅))
        (.sum {2} (.sum {3} (.prob {1, 2, 3} ∅ ∅)))) .one)) .one)) := by
  decide

/-- The computed formula is derivable from `P(y | do x)` (`Formula.idFormula_derives`). -/
theorem fd_derives_formula : Derives fdG {0} (Expr.query {3} {1}) (idFormula fdG {0} {1} {3}) :=
  (idFormula_derives fdG {0} {1} {3} (by decide) (by decide) (by decide) (by decide)
    fd_idCheck).1

/-- **The computed expression evaluates to the front-door formula**, in every model on the
front-door graph with a positive observed marginal. -/
theorem fd_formula_eval {α : Fin 4 → Type*} (M : fdG.CausalModel α)
    (hpos : ∀ a, M.marginal ({0} : Finset (Fin 4))ᶜ a ≠ 0) :
    eval M (idFormula fdG {0} {1} {3}) = eval M fdKnown := by
  rw [← derives_sound fd_derives_formula M hpos, derives_sound fd_derives_known M hpos]

/-- Both are the effect `P(y | do x)`. -/
theorem fd_formula_effect {α : Fin 4 → Type*} (M : fdG.CausalModel α)
    (hpos : ∀ a, M.marginal ({0} : Finset (Fin 4))ᶜ a ≠ 0) (σ : ∀ v, α v) :
    eval M (idFormula fdG {0} {1} {3}) σ = doProb M {1} {3} σ := by
  rw [← derives_sound fd_derives_formula M hpos, eval_query]

/-! ## The back door -/

/-- The back-door graph: `z → x`, `z → y`, `x → y`, with `z = 0`, `x = 1`, `y = 2`, all
observed. -/
def bdG : DAG (Fin 3) where
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)
  decEdge := fun u v => inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)))
  rank v := v.val
  rank_strict_mono := by decide

/-- The back-door formula `Σ_z P(y | z, x) · P(z)` on `bdG`. -/
def bdKnown : Expr (Fin 3) :=
  .sum {0} (.mul (.prob {2} {0, 1} ∅) (.prob {0} ∅ ∅))

/-- The ID check says yes for `P(y | do x)` on the back-door graph. -/
theorem bd_idCheck : IdAlgo.idCheck bdG ∅ {1} {2} = true := by decide

/-- **Pearl's derivation of the back-door formula** in the do-calculus. -/
theorem bd_derives_known : Derives bdG ∅ (Expr.query {2} {1}) bdKnown := by
  -- `P(y | do x) = Σ_z P(y | z, do x) · P(z | do x)`
  have s1 : Derives bdG ∅ (Expr.query {2} {1}) (.sum {0} (.prob ({2} ∪ {0}) ∅ {1})) :=
    Derives.marg {2} ∅ {1} {0} (by decide)
  have s2 := Derives.chain (G := bdG) (U := ∅) {2} {0} ∅ {1}
  -- `P(y | z, x) = P(y | z, do x)` (rule 2: `y ⊥ x | z` in `G_{x̲}`)
  have s3 : Derives bdG ∅ (.prob {2} ({1} ∪ {0}) ∅) (.prob {2} {0} (∅ ∪ {1})) :=
    Derives.rule2 ∅ {2} {1} {0} (by decide) (by decide) (by decide) (by decide) (by decide)
  -- `P(z | do x) = P(z)` (rule 3: `z ⊥ x` in `G_{x̄}`)
  have s4 : Derives bdG ∅ (.prob {0} ∅ (∅ ∪ {1})) (.prob {0} ∅ ∅) := by
    refine Derives.rule3 ∅ {0} {1} ∅ (by decide) (by decide) (by decide) (by decide) ?_
    rw [Adjustment.Z2_empty]
    decide
  exact s1.trans <| Derives.sum _ <| s2.trans <| Derives.mul
    ((Derives.of_eq (by decide)).trans <| s3.symm.trans <| Derives.of_eq (by decide))
    ((Derives.of_eq (by decide)).trans s4)

/-- **The computed back-door formula**, written out. -/
theorem bd_idFormula : idFormula bdG ∅ {1} {2} =
    .sum {0} (.mul (.sum ∅ (.mul (.div (.prob {0, 1, 2} ∅ ∅) (.sum {2} (.prob {0, 1, 2} ∅ ∅)))
      .one))
      (.mul (.sum ∅ (.mul (.div (.sum {1} (.sum {2} (.prob {0, 1, 2} ∅ ∅)))
        (.sum {0} (.sum {1} (.sum {2} (.prob {0, 1, 2} ∅ ∅))))) .one)) .one)) := by
  decide

/-- The computed formula is derivable from `P(y | do x)` (`Formula.idFormula_derives`). -/
theorem bd_derives_formula : Derives bdG ∅ (Expr.query {2} {1}) (idFormula bdG ∅ {1} {2}) :=
  (idFormula_derives bdG ∅ {1} {2} (by decide) (by decide) (by decide) (by decide)
    bd_idCheck).1

/-- **The computed expression evaluates to the back-door formula**, in every model on the
back-door graph with a positive marginal. -/
theorem bd_formula_eval {α : Fin 3 → Type*} (M : bdG.CausalModel α)
    (hpos : ∀ a, M.marginal (∅ : Finset (Fin 3))ᶜ a ≠ 0) :
    eval M (idFormula bdG ∅ {1} {2}) = eval M bdKnown := by
  rw [← derives_sound bd_derives_formula M hpos, derives_sound bd_derives_known M hpos]

/-- Both are the effect `P(y | do x)`. -/
theorem bd_formula_effect {α : Fin 3 → Type*} (M : bdG.CausalModel α)
    (hpos : ∀ a, M.marginal (∅ : Finset (Fin 3))ᶜ a ≠ 0) (σ : ∀ v, α v) :
    eval M (idFormula bdG ∅ {1} {2}) σ = doProb M {1} {2} σ := by
  rw [← derives_sound bd_derives_formula M hpos, eval_query]

end Examples.FormulaExamples
