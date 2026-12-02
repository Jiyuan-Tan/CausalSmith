/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Formula.Block
public import PearlDoCalculus.DoCalc.Complete

/-!
# The identifying formula for `P(Y | do(X))`

This file computes the expression that `DoCalc.docalc_complete` shows to exist: when the
ID check says yes, `idFormula G U X Y` is an expression without `do` over observed
variables, and `P(Y | do(X))` derives it (`docs/design-formula.md`, unit 1).

**The function** follows the ID check (`IdAlgo.idCheck`). Write `S = An(Y)` in `G_{X̄}` and
`D = (S ∖ U) ∖ X` (`effectSet`). The c-components `C_y = ccIn (G_{X̄}) U S {y}` of the
vertices `y ∈ D` are listed by `components`: the largest `y ∈ D` in the order of `V` gives
the first block, and the list goes on with `D ∖ C_y`. This replaces `Finset.toList` in the
proof of `docalc_complete`. Then

  `idFormula G U X Y = Σ_{D ∖ Y} ∏_{C} topExpr G U C`,

with one run of IDENTIFY from `V` per block (`Formula.topExpr`).

**The theorem** (`idFormula_derives`). Under the hypotheses of `docalc_complete`, with
`idCheck G U X Y = true` in place of identifiability, `P(Y | do(X))` derives
`idFormula G U X Y`, which has no `do` and only observed variables. The proof is that of
`docalc_complete`: the outer frame (`Derives.query_ancIn`), the factorization of `Q[D]`
over the blocks of the list (`Derives.qExpr_factor_list`), and `topExpr_spec` for each
block (`Derives.prodExpr_map`).

**The list of blocks** (`components_spec`). For `D ⊆ S` and enough fuel, every block of
`components H U S n D` is `C_y` for some `y ∈ D`; the blocks are pairwise disjoint, since
each later block is the c-component of a vertex outside the earlier ones and c-components
are equal or disjoint (`DoCalc.ccIn_eq_or_disjoint`); and they cover `D`.

**Main results.** `Formula.components`, `Formula.components_spec`, `Formula.effectSet`,
`Formula.effectComponents`, `Formula.idFormula`, `Formula.idFormula_derives`.
-/

@[expose] public section

open PearlDoCalculus DAG DoCalculus DoCalc IdAlgo

namespace Formula

variable {V : Type*} [Fintype V] [LinearOrder V] [DecidableEq V]

/-! ## The c-components, as a list -/

/-- **The c-components of the vertices of `D`**, as a list, with fuel `n`: the c-component
`ccIn H U S {y}` of the largest `y ∈ D`, then the blocks of what is left of `D`. -/
def components (H : DAG V) (U S : Finset V) : ℕ → Finset V → List (Finset V)
  | 0, _ => []
  | n + 1, D =>
    if h : D.Nonempty then
      ccIn H U S {D.max' h} :: components H U S n (D \ ccIn H U S {D.max' h})
    else []

/-- **The list of blocks.** For `D ⊆ S` and fuel at least `|D|`: every block is the
c-component of a vertex of `D`, the blocks are pairwise disjoint, and they cover `D`. -/
theorem components_spec (H : DAG V) (U S : Finset V) :
    ∀ (n : ℕ) (D : Finset V), D ⊆ S → D.card ≤ n →
      (∀ C ∈ components H U S n D, ∃ y ∈ D, C = ccIn H U S {y}) ∧
      (components H U S n D).Pairwise Disjoint ∧
      (∀ v ∈ D, ∃ C ∈ components H U S n D, v ∈ C) := by
  intro n
  induction n with
  | zero =>
    intro D _ hn
    have hD : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hn)
    subst hD
    simp [components]
  | succ n ih =>
    intro D hDS hn
    by_cases h : D.Nonempty
    · simp only [components, dif_pos h]
      -- the first block, of the largest vertex `y`
      have hy : D.max' h ∈ D := Finset.max'_mem D h
      have hyC : D.max' h ∈ ccIn H U S {D.max' h} := cc_sup H U S _ (Finset.mem_singleton_self _)
      have hlt : (D \ ccIn H U S {D.max' h}).card ≤ n := by
        have : (D \ ccIn H U S {D.max' h}).card < D.card :=
          Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub =>
            (Finset.mem_sdiff.mp (hsub hy)).2 hyC⟩
        omega
      obtain ⟨hmem, hdisj, hcov⟩ := ih _ (Finset.sdiff_subset.trans hDS) hlt
      refine ⟨fun C hC => ?_, List.pairwise_cons.mpr ⟨fun C hC => ?_, hdisj⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hC with rfl | hC
        · exact ⟨_, hy, rfl⟩
        · obtain ⟨z, hz, rfl⟩ := hmem C hC
          exact ⟨z, (Finset.mem_sdiff.mp hz).1, rfl⟩
      · -- a later block is the c-component of a vertex outside the first one
        obtain ⟨z, hz, rfl⟩ := hmem C hC
        obtain ⟨hzD, hzC⟩ := Finset.mem_sdiff.mp hz
        refine (ccIn_eq_or_disjoint (hDS hy) (hDS hzD)).resolve_left fun heq => hzC ?_
        rw [heq]
        exact cc_sup H U S _ (Finset.mem_singleton_self z)
      · by_cases hvC : v ∈ ccIn H U S {D.max' h}
        · exact ⟨_, List.mem_cons_self, hvC⟩
        · obtain ⟨C, hC, hvC'⟩ := hcov v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩)
          exact ⟨C, List.mem_cons_of_mem _ hC, hvC'⟩
    · have hD : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst hD
      simp [components]

/-! ## The formula -/

/-- The set `D = An(Y) ∖ U ∖ X` of the ID check, with the ancestors taken in `G_{X̄}`. -/
def effectSet (G : DAG V) (U X Y : Finset V) : Finset V :=
  (ancIn (cutIn G X) Finset.univ Y \ U) \ X

/-- The c-components of the ID check, one per block, as a list. -/
def effectComponents (G : DAG V) (U X Y : Finset V) : List (Finset V) :=
  components (cutIn G X) U (ancIn (cutIn G X) Finset.univ Y) (effectSet G U X Y).card
    (effectSet G U X Y)

/-- **The identifying formula for `P(Y | do(X))`**: `Σ_{D ∖ Y} ∏_C topExpr G U C` over the
c-components `C` of the ID check. -/
def idFormula (G : DAG V) (U X Y : Finset V) : Expr V :=
  .sum (effectSet G U X Y \ Y) (prodExpr ((effectComponents G U X Y).map (topExpr G U)))

/-- **The computed formula is derivable.** With the latents as roots, `X` and `Y` observed
and disjoint: if the ID check says yes, then `P(Y | do(X))` derives `idFormula G U X Y`, an
expression without `do` that mentions only observed variables. -/
theorem idFormula_derives (G : DAG V) (U X Y : Finset V)
    (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ)
    (hXY : ∀ y ∈ Y, y ∉ X) (h : idCheck G U X Y = true) :
    Derives G U (Expr.query Y X) (idFormula G U X Y) ∧
      (idFormula G U X Y).DoFree ∧ (idFormula G U X Y).vars ⊆ Uᶜ := by
  have hS := ancIn_cutIn_closed G X Y
  have hDS : effectSet G U X Y ⊆ ancIn (cutIn G X) Finset.univ Y :=
    Finset.sdiff_subset.trans Finset.sdiff_subset
  have hDO : effectSet G U X Y ⊆ Uᶜ := fun v hv =>
    Finset.mem_compl.mpr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
  obtain ⟨hmem, hdisj, hcov⟩ := components_spec (cutIn G X) U _ _ _ hDS le_rfl
  -- every block is a `C_y` with `y ∈ D`
  have hblock : ∀ C ∈ effectComponents G U X Y, ∃ y,
      (y ∈ ancIn (cutIn G X) Finset.univ Y ∧ y ∉ U ∧ y ∉ X) ∧
        C = ccIn (cutIn G X) U (ancIn (cutIn G X) Finset.univ Y) {y} := by
    intro C hC
    obtain ⟨y, hy, rfl⟩ := hmem C hC
    simp only [effectSet, Finset.mem_sdiff] at hy
    exact ⟨y, ⟨hy.1.1, hy.1.2, hy.2⟩, rfl⟩
  -- 1. the outer frame `P(Y | do(X)) = Σ_{D ∖ Y} Q[D]`
  have h1 : Derives G U (Expr.query Y X)
      (.sum (effectSet G U X Y \ Y) (.prob (effectSet G U X Y) ∅ (Uᶜ \ effectSet G U X Y))) :=
    Derives.query_ancIn X Y hXO hY (Finset.disjoint_left.mpr hXY)
  rw [← qExpr_of_subset U hDO] at h1
  -- 2. the factorization `Q[D] = ∏ Q[C]` over the blocks of the list
  have h2 := Derives.qExpr_factor_list hroot (effectComponents G U X Y)
    (T := effectSet G U X Y)
    (fun C hC u hu v hv e => by
      obtain ⟨y, ⟨hyS, -, -⟩, rfl⟩ := hblock C hC
      simp only [effectSet, Finset.mem_sdiff] at hv
      exact ccIn_closed_in hS hyS u hu v (Finset.mem_sdiff.mpr ⟨hv.1.1, hv.2⟩) e)
    hdisj (fun v hv => hcov v (Finset.mem_sdiff.mp hv).1)
  have h2' : Derives G U (qExpr U (effectSet G U X Y))
      (prodExpr ((effectComponents G U X Y).map (qExpr U))) := by
    refine Derives.trans h2 (Derives.of_eq (congrArg prodExpr
      (List.map_congr_left fun C hC => ?_)))
    obtain ⟨y, ⟨hyS, -, hyX⟩, rfl⟩ := hblock C hC
    exact qExpr_inter_ccIn hXO hyS hyX
  -- 3. each block runs IDENTIFY from `V`
  have htop : ∀ C ∈ effectComponents G U X Y, identifyTop G U C = true := by
    intro C hC
    obtain ⟨y, ⟨hyS, hyU, hyX⟩, rfl⟩ := hblock C hC
    unfold idCheck at h
    exact of_decide_eq_true h y hyS hyU hyX
  have h3 := Derives.prodExpr_map (G := G) (U := U) (effectComponents G U X Y)
    (f := qExpr U) (g := topExpr G U) fun C hC => (topExpr_spec hroot (htop C hC)).2.2
  -- 4. assembly
  refine ⟨Derives.trans h1 (Derives.sum _ (Derives.trans h2' h3)),
    doFree_prodExpr fun e he => ?_,
    Expr.vars_sum_subset (Finset.sdiff_subset.trans hDO) (vars_prodExpr_subset fun e he => ?_)⟩
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp he
    exact topExpr_doFree hroot (htop C hC)
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp he
    exact (topExpr_spec hroot (htop C hC)).2.1

end Formula
