/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Idc.Derivation
public import PearlDoCalculus.Hedge.Complete

/-!
# Completeness of IDC, case 1: the condition is identifiable

Part B of `docs/design-idc.md` proves that the IDC check is complete: if it says no,
`P(Y | do(X), W)` is not identifiable. After the moves of Part A no vertex of `W` is
movable, and the ID check fails for `P(Y ∪ W | do X)`. The proof has two cases. This file
does case 1, where the ID check says yes for the condition `P(W | do X)`
(`docs/design-idc.md`, "Part B, step 3", case 1). Nothing new is constructed.

**How the proof goes.**

1. *Back from `IdentifiableCond` to values* (`eval_eq_of_identifiableCond`). The converse
   of `identifiableCond_of_eval`: conditional identifiability makes two models with the
   same positive observed marginal give `prob Y W X` the same value at every total
   assignment. The cross-multiplied equation is divided by the positive, finite
   denominators (`DoCalc.doProb_ne_zero`).
2. *The joint from the conditional and the condition* (`identifiable_union`). If
   `P(Y | do X, W)` and `P(W | do X)` are identifiable, so is `P(Y ∪ W | do X)`: the two
   models have equal ratios `P_x(y, w) / P_x(w)` and equal positive denominators
   `P_x(w)`, so equal numerators. The bridge from values to `Identifiable` is
   `identifiable_of_doProb`.
3. *Case 1* (`idc_only_if_case1`). The ID check fails for `P(Y ∪ W | do X)`, so there is
   a hedge (`Hedge.idCheck_false_hedge`), and the effect on `Y ∪ W` is not identifiable
   with the value types `Hedge.PM.Val2 U` (`Hedge.PM.hedge_not_ident_Y`). The ID check
   says yes for `P(W | do X)`, so that effect is identifiable (`IdAlgo.idCheck_sound`).
   By step 2, `P(Y | do X, W)` is not identifiable.

**Main results.** `eval_eq_of_identifiableCond`, `identifiable_of_doProb`,
`identifiable_union`, `idc_only_if_case1`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Identification DoCalc Classical

namespace Idc

variable {V : Type*} [DecidableEq V] [Fintype V] {G : DAG V} {α : V → Type*}

/-- **Conditional identifiability gives equal values.** If `P(Y | do(X), W)` is
identifiable in the sense of `IdentifiableCond`, two models with the same positive
observed marginal give `prob Y W X` the same value at every total assignment. The converse
of `identifiableCond_of_eval`. -/
theorem eval_eq_of_identifiableCond {U X Y W : Finset V} (hXO : X ⊆ Uᶜ) (hWO : W ⊆ Uᶜ)
    (hc : IdentifiableCond G α Uᶜ X Y ∅ W) (M₁ M₂ : G.CausalModel α)
    (hM : M₁.marginal Uᶜ = M₂.marginal Uᶜ) (hpos : ∀ a, M₁.marginal Uᶜ a ≠ 0) :
    eval M₁ (.prob Y W X) = eval M₂ (.prob Y W X) := by
  have hpos₂ : ∀ a, M₂.marginal Uᶜ a ≠ 0 := fun a => hM ▸ hpos a
  funext σ
  have e := hc M₁ M₂ hM hpos (valuesOn σ X) (valuesOn σ (Y ∪ ∅ ∪ (X ∪ W)))
  rw [restrict_valuesOn] at e
  change doProb M₁ X _ σ * doProb M₂ X _ σ = doProb M₂ X _ σ * doProb M₁ X _ σ at e
  have hn : ∀ M : G.CausalModel α, doProb M X (Y ∪ ∅ ∪ (X ∪ W)) σ = doProb M X (Y ∪ W) σ :=
    fun M => doProb_eq_of_union_eq M (Finset.Subset.refl X)
      (Finset.ext fun v => by simp only [Finset.mem_union, Finset.notMem_empty]; tauto) σ
  have hd : ∀ M : G.CausalModel α, doProb M X (∅ ∪ (X ∪ W)) σ = doProb M X W σ :=
    fun M => doProb_eq_of_union_eq M (Finset.Subset.refl X)
      (Finset.ext fun v => by simp only [Finset.mem_union, Finset.notMem_empty]; tauto) σ
  rw [hn, hn, hd, hd] at e
  rw [eval_prob, eval_prob, ENNReal.div_eq_div_iff (doProb_ne_zero M₂ U hpos₂ hXO hWO σ)
    (doProb_ne_top M₂ X W σ) (doProb_ne_zero M₁ U hpos hXO hWO σ) (doProb_ne_top M₁ X W σ)]
  rw [mul_comm]
  exact e.trans (mul_comm _ _)

/-- **Equal values give identifiability.** If any two models with the same positive
observed marginal give `doProb M X S` the same value at every total assignment, then
`P(S | do X)` is identifiable. -/
theorem identifiable_of_doProb {O X S : Finset V}
    (h : ∀ M₁ M₂ : G.CausalModel α, M₁.marginal O = M₂.marginal O →
      (∀ a, M₁.marginal O a ≠ 0) → ∀ σ, doProb M₁ X S σ = doProb M₂ X S σ) :
    Identifiable G α O X S := by
  intro M₁ M₂ hM hpos t
  have : ∀ v, Nonempty (α v) := nonempty_of_model M₁
  let σ : ∀ v, α v := fun v => if hv : v ∈ S ∪ X then t ⟨v, hv⟩ else Classical.arbitrary _
  have key := h M₁ M₂ hM hpos σ
  have hS : ∀ (T : Finset V) (hT : T ⊆ S ∪ X), valuesOn σ T = t.restrict hT := by
    intro T hT
    funext ⟨v, hv⟩
    show (if h : v ∈ S ∪ X then t ⟨v, h⟩ else _) = t ⟨v, hT hv⟩
    rw [dif_pos (hT hv)]
  unfold doProb at key
  rwa [hS X Finset.subset_union_right, hS S Finset.subset_union_left] at key

/-- **The joint from the conditional and the condition.** If `P(Y | do(X), W)` and
`P(W | do X)` are identifiable, with `X` and `W` observed, then so is
`P(Y ∪ W | do X)`. -/
theorem identifiable_union {U X Y W : Finset V} (hXO : X ⊆ Uᶜ) (hWO : W ⊆ Uᶜ)
    (hc : IdentifiableCond G α Uᶜ X Y ∅ W) (hW : Identifiable G α Uᶜ X W) :
    Identifiable G α Uᶜ X (Y ∪ W) := by
  refine identifiable_of_doProb fun M₁ M₂ hM hpos σ => ?_
  have hpos₂ : ∀ a, M₂.marginal Uᶜ a ≠ 0 := fun a => hM ▸ hpos a
  have e := congrFun (eval_eq_of_identifiableCond hXO hWO hc M₁ M₂ hM hpos) σ
  have hd : doProb M₁ X W σ = doProb M₂ X W σ := by
    unfold doProb
    rw [ident_marginal_eq hW M₁ M₂ hM hpos]
  rw [eval_prob, eval_prob, hd] at e
  have h0 := doProb_ne_zero M₂ U hpos₂ hXO hWO σ
  have ht := doProb_ne_top M₂ X W σ
  rw [ENNReal.div_eq_div_iff h0 ht h0 ht] at e
  exact (ENNReal.mul_right_inj h0 ht).mp e

/-- **Completeness of IDC, case 1.** With the latents as roots, `X`, `Y`, `W` observed
and pairwise disjoint: if the ID check fails for `P(Y ∪ W | do X)` but says yes for
`P(W | do X)`, then `P(Y | do(X), W)` is not identifiable, with the value types
`Hedge.PM.Val2 U`. -/
theorem idc_only_if_case1 (G : DAG V) (U X Y W : Finset V)
    (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hWO : W ⊆ Uᶜ)
    (hYX : Disjoint Y X) (hXW : Disjoint X W)
    (hW : IdAlgo.idCheck G U X W = true) (h : IdAlgo.idCheck G U X (Y ∪ W) = false) :
    ¬ IdentifiableCond G (Hedge.PM.Val2 U) Uᶜ X Y ∅ W := by
  intro hc
  obtain ⟨F, F', hH⟩ := Hedge.idCheck_false_hedge G U X (Y ∪ W) hXO h
  have hYWO : Y ∪ W ⊆ Uᶜ := Finset.union_subset hY hWO
  refine Hedge.PM.hedge_not_ident_Y G U hH hroot (fun v hv => Finset.mem_compl.mp (hXO hv))
    (fun v hv => Finset.mem_compl.mp (hYWO hv)) (fun v hv hvX => ?_)
    (identifiable_union hXO hWO hc (IdAlgo.idCheck_sound G U X W hXO hWO hW))
  rcases Finset.mem_union.mp hv with hvY | hvW
  · exact Finset.disjoint_left.mp hYX hvY hvX
  · exact Finset.disjoint_left.mp hXW hvX hvW

end Idc
