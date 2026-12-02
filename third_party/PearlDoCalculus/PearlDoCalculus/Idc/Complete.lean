/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Idc.CaseTwo

/-!
# Completeness of IDC and the triangle

This file finishes Part B of `docs/design-idc.md`: the IDC check is complete. With the
latents as roots and `X`, `Y`, `W` observed and pairwise disjoint, if the IDC check says no
for `P(Y | do(X), W)`, the conditional effect is not identifiable with the value types
`CVal U` (`idc_only_if`). With soundness and the derivations of Part A this closes the
triangle: the IDC check says yes, the conditional effect is identifiable for every family
of value types, and it derives an expression without `do` are equivalent
(`idc_triangle`).

**How the proof goes.**

1. *Case 1 for the value types of case 2* (`idc_only_if_case1_CVal`). Case 1
   (`Idc/CaseOne`) is proved with the value types `Val2 U`. Here the hedge models for
   `P_x(Y ∪ W)` are paired with a channel of fair coins and no switch (`trivSpec`,
   `joint_Msw0`), which changes neither the observed law nor positivity, and divides out of
   every marginal under `do(x)`. So the gap of the hedge models on `Y ∪ W` survives.
2. *Back through the moved set* (`identifiableCond_moved`). By rule 2, every model with a
   positive observed law gives `P(Y | do X, W)` and `P(Y | do(X ∪ M), W ∖ M)` the same
   value, for the moved set `M` (`derives_moved`, `derives_sound`). So conditional
   identifiability for `(X, W)` gives it for `(X ∪ M, W ∖ M)`.
3. *The only-if direction* (`idc_only_if`). After the moves no node of `W ∖ M` is movable
   (`not_movable_movedSet`), and the ID check fails for `P(Y ∪ (W ∖ M) | do(X ∪ M))`. If it
   says yes for the condition `P(W ∖ M | do(X ∪ M))`, case 1 applies; otherwise case 2.
4. *The triangle* (`idc_triangle`, `idcCheck_iff`). Yes gives a derivation
   (`idcCheck_derives`), a derivation gives identifiability for every family
   (`identifiableCond_of_derives`), and identifiability for `CVal U` gives yes (step 3).

**Main results.** `Idc.idc_only_if_case1_CVal`, `Idc.identifiableCond_moved`,
`Idc.idc_only_if`, `Idc.idcCheck_iff`, `Idc.idc_triangle`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Identification DoCalc
open scoped ENNReal

namespace Idc

variable {V : Type*} [DecidableEq V] [Fintype V]

/-! ## Case 1 for the value types `CVal U` -/

section trivial

variable (G : DAG V)

/-- The channel of fair coins: no inputs, every bit fair. -/
noncomputable def trivSpec : BitSpec G (PK V) where
  inp _ _ := ∅
  law _ _ := fair
  edge _ _ _ h := absurd h (Finset.notMem_empty _)

/-- Under `do(x)`, the channel of fair coins gives every assignment that agrees with `x` on
`X` positive weight. -/
lemma joint_do_triv_ne_zero (X : Finset V)
    (xγ : Assignment (α := fun _ : V => PK V → ZMod 2) X)
    (p : Assignment (α := fun _ : V => PK V → ZMod 2) (Finset.univ : Finset V))
    (hp : ∀ v (hv : v ∈ X), p ⟨v, Finset.mem_univ v⟩ = xγ ⟨v, hv⟩) :
    (doModel (BN (trivSpec G)) X xγ).fullJoint p ≠ 0 := by
  rw [joint_do_BN (trivSpec G) X xγ (fun _ _ _ => rfl)]
  refine Finset.prod_ne_zero_iff.mpr fun e _ => ?_
  have hn : nmap (trivSpec G) p e = p ⟨e.1, Finset.mem_univ _⟩ e.2 := by
    unfold nmap
    show _ + ∑ e' ∈ (∅ : Finset (V × PK V)), _ = _
    rw [Finset.sum_empty, add_zero]
  rw [hn]
  unfold lawDo
  split_ifs with h
  · rw [PMF.pure_apply, if_pos (congrFun (hp e.1 h) e.2)]
    exact one_ne_zero
  · exact fair_pos _

end trivial

open Hedge Hedge.PM in
/-- **Completeness of IDC, case 1, with the value types `CVal U`.** If the ID check says yes
for `P(W | do X)` and no for `P(Y ∪ W | do X)`, then `P(Y | do X, W)` is not identifiable
with the value types `CVal U`. -/
theorem idc_only_if_case1_CVal (G : DAG V) (U X Y W : Finset V)
    (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hWO : W ⊆ Uᶜ)
    (hYX : Disjoint Y X) (hXW : Disjoint X W)
    (hW : IdAlgo.idCheck G U X W = true) (h : IdAlgo.idCheck G U X (Y ∪ W) = false) :
    ¬ IdentifiableCond G (CVal U) Uᶜ X Y ∅ W := by
  classical
  intro hc
  have hid : Identifiable G (CVal U) Uᶜ X (Y ∪ W) :=
    identifiable_union hXO hWO hc (IdAlgo.idCheck_sound G U X W hXO hWO hW)
  have hXU : ∀ v ∈ X, v ∉ U := fun v hv => Finset.mem_compl.mp (hXO hv)
  have hSU : ∀ v ∈ Y ∪ W, v ∉ U := fun v hv => Finset.mem_compl.mp
    ((Finset.union_subset hY hWO) hv)
  have hSX : ∀ v ∈ Y ∪ W, v ∉ X := fun v hv hvX => by
    rcases Finset.mem_union.mp hv with h1 | h1
    · exact Finset.disjoint_left.mp hYX h1 hvX
    · exact Finset.disjoint_left.mp hXW hvX h1
  obtain ⟨F, F', hH⟩ := idCheck_false_hedge G U X (Y ∪ W) hXO h
  obtain ⟨D, dd, hD, ⟨T⟩, ⟨T'⟩⟩ := hedge_data G U hH hroot
  let B := BN (trivSpec G)
  let rd : (PK V → ZMod 2) → ZMod 2 := fun _ => 0
  let M : Bool → G.CausalModel (fun v => Val2 U v × (PK V → ZMod 2)) := fun two =>
    Msw (β := Val2 U) (γ := fun _ => PK V → ZMod 2) (MP G U F F' D X (Y ∪ W) two) B D.ρ rd
      (fun _ => 0)
  have hJ : ∀ two : Bool, ∀ s, (M two).fullJoint s =
      (MP G U F F' D X (Y ∪ W) two).fullJoint (undo rd (fun _ => 0) s) * B.fullJoint (sndS s) :=
    fun two => joint_Msw0 (β := Val2 U) (γ := fun _ => PK V → ZMod 2)
      (MP G U F F' D X (Y ∪ W) two) B rd
  have hB : ∀ p, B.fullJoint p ≠ 0 := fun p => by
    rw [joint_BN]
    exact Finset.prod_ne_zero_iff.mpr fun e _ => fair_pos _
  have hM : (M false).marginal Uᶜ = (M true).marginal Uᶜ :=
    marg_Msw_eq (β := Val2 U) (γ := fun _ => PK V → ZMod 2) rd (fun _ => 0)
      (MP G U F F' D X (Y ∪ W) false) (MP G U F F' D X (Y ∪ W) true) B (hJ false) (hJ true)
      (marg2_eq G U F F' D X (Y ∪ W) hH hD hroot T (fun v hv => Finset.mem_compl.mp hv))
  have hpos : ∀ a, (M false).marginal Uᶜ a ≠ 0 :=
    marg_Msw_ne_zero (β := Val2 U) (γ := fun _ => PK V → ZMod 2) rd (fun _ => 0)
      (MP G U F F' D X (Y ∪ W) false) B (hJ false)
      (pos2 G U F F' D X (Y ∪ W) hH hD T' (fun v hv => Finset.mem_compl.mp hv)) hB
  let x : Assignment (α := CVal U) X := fun _ => (0, 0)
  have heq := ident_marginal_eq hid (M false) (M true) hM hpos x
  -- the marginal of a switched model without a switch splits off the channel
  let c : ℝ≥0∞ := ∑' p, (doModel B X (fun u => (x u).2)).fullJoint p *
    (if p.restrict (Finset.subset_univ (Y ∪ W)) = (fun _ => (0 : PK V → ZMod 2)) then 1 else 0)
  have hsplit : ∀ (two : Bool) (oβ : Assignment (α := Val2 U) (Y ∪ W)),
      (doModel (M two) X x).marginal (Y ∪ W) (fun u => (oβ u, 0)) =
        c * (doModel (MP G U F F' D X (Y ∪ W) two) X (fun u => (x u).1)).marginal (Y ∪ W) oβ := by
    intro two oβ
    unfold CausalModel.marginal
    rw [marg_of_joint (β := Val2 U) (γ := fun _ => PK V → ZMod 2) rd (fun _ => 0) _ _ _
      (joint_do_Msw0 (β := Val2 U) (γ := fun _ => PK V → ZMod 2)
        (MP G U F F' D X (Y ∪ W) two) B rd x)]
    have hu : ∀ p : Assignment (α := fun _ : V => PK V → ZMod 2) (Finset.univ : Finset V),
        undoOn (β := Val2 U) (γ := fun _ => PK V → ZMod 2) (u0 := D.ρ) rd (fun _ => 0)
          (fun u => oβ u) p = oβ := fun p => funext fun u => by
      unfold undoOn
      split_ifs <;> simp
    simp_rw [hu]
    rw [ENNReal.tsum_mul_right]
  have hc0 : c ≠ 0 := by
    intro h0
    have := ENNReal.tsum_eq_zero.mp h0 (fun _ => 0)
    rcases mul_eq_zero.mp this with h1 | h1
    · exact joint_do_triv_ne_zero G X _ _ (fun _ _ => rfl) h1
    · split_ifs at h1 with hcond
      · exact one_ne_zero h1
      · exact hcond (funext fun _ => rfl)
  have hct : c ≠ ⊤ := tsum_pmf_mul_ne_top _ _ fun p => by split_ifs <;> simp
  have hmarg : (doModel (MP G U F F' D X (Y ∪ W) false) X (fun u => (x u).1)).marginal (Y ∪ W) =
      (doModel (MP G U F F' D X (Y ∪ W) true) X (fun u => (x u).1)).marginal (Y ∪ W) := by
    ext oβ
    have e := congrArg (fun q => q (fun u => (oβ u, (0 : PK V → ZMod 2)))) heq
    rw [hsplit, hsplit] at e
    exact (ENNReal.mul_right_inj hc0 hct).mp e
  -- the parity of the tail bits on `Y ∪ W` would have the same law
  have hq : (doModel (MP G U F F' D X (Y ∪ W) false) X (fun u => (x u).1)).fullJoint.map
        (Yb U (Y ∪ W)) =
      (doModel (MP G U F F' D X (Y ∪ W) true) X (fun u => (x u).1)).fullJoint.map
        (Yb U (Y ∪ W)) := by
    rw [← Yb_comp U (Y ∪ W), ← PMF.map_comp, ← PMF.map_comp]
    exact congrArg (fun q => q.map (YbY U (Y ∪ W))) hmarg
  have h1 := Yb_half G U F F' D X (Y ∪ W) hH hD hroot hXU T' (fun u => (x u).1)
  have h2 := Yb_biased G U F F' D X (Y ∪ W) hH hD hroot hSU hSX (fun u => (x u).1)
  rw [hq] at h1
  exact h2 h1.symm

/-! ## Back through the moved set -/

/-- **Conditional identifiability passes to the moves.** If `P(Y | do X, W)` is
identifiable, so is `P(Y | do(X ∪ M), W ∖ M)` for the moved set `M`. -/
theorem identifiableCond_moved {G : DAG V} {α : V → Type*} {U X Y W : Finset V}
    (hXO : X ⊆ Uᶜ) (hWO : W ⊆ Uᶜ) (hYX : Disjoint Y X) (hYW : Disjoint Y W)
    (hXW : Disjoint X W) (hc : IdentifiableCond G α Uᶜ X Y ∅ W) :
    IdentifiableCond G α Uᶜ (X ∪ movedSet G X Y W) Y ∅ (W \ movedSet G X Y W) := by
  have hMW := movedSet_subset G X Y W
  refine identifiableCond_of_eval (Finset.union_subset hXO (hMW.trans hWO))
    (Finset.sdiff_subset.trans hWO) fun M₁ M₂ hM hpos => ?_
  have hpos₂ : ∀ a, M₂.marginal Uᶜ a ≠ 0 := fun a => hM ▸ hpos a
  have hd := derives_moved (G := G) (U := U) hXO hWO hYX hYW hXW
  rw [← derives_sound hd M₁ hpos, ← derives_sound hd M₂ hpos₂]
  exact eval_eq_of_identifiableCond hXO hWO hc M₁ M₂ hM hpos

/-! ## The only-if direction and the triangle -/

/-- **Completeness of IDC.** With the latents as roots and `X`, `Y`, `W` observed and
pairwise disjoint: if the IDC check says no for `P(Y | do(X), W)`, the conditional effect
is not identifiable with the value types `CVal U`. -/
theorem idc_only_if (G : DAG V) (U X Y W : Finset V) (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hWO : W ⊆ Uᶜ)
    (hYX : Disjoint Y X) (hYW : Disjoint Y W) (hXW : Disjoint X W)
    (h : idcCheck G U X Y W = false) :
    ¬ IdentifiableCond G (CVal U) Uᶜ X Y ∅ W := by
  intro hc
  have hMW := movedSet_subset G X Y W
  have hc' := identifiableCond_moved hXO hWO hYX hYW hXW hc
  have hX' : X ∪ movedSet G X Y W ⊆ Uᶜ := Finset.union_subset hXO (hMW.trans hWO)
  have hW' : W \ movedSet G X Y W ⊆ Uᶜ := Finset.sdiff_subset.trans hWO
  have hYX' : Disjoint Y (X ∪ movedSet G X Y W) := Finset.disjoint_union_right.mpr
    ⟨hYX, Finset.disjoint_of_subset_right hMW hYW⟩
  have hYW' : Disjoint Y (W \ movedSet G X Y W) :=
    Finset.disjoint_of_subset_right Finset.sdiff_subset hYW
  have hXW' : Disjoint (X ∪ movedSet G X Y W) (W \ movedSet G X Y W) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hXW,
      Finset.disjoint_sdiff⟩
  have hmov : ∀ w, ¬ Movable G (X ∪ movedSet G X Y W) Y ∅ (W \ movedSet G X Y W) w := by
    intro w hm
    apply not_movable_movedSet (G := G) (X := X) (Y := Y) (W := W) w
    unfold Movable at hm ⊢
    simpa only [Finset.union_empty] using hm
  cases hcW : IdAlgo.idCheck G U (X ∪ movedSet G X Y W) (W \ movedSet G X Y W) with
  | true =>
    exact idc_only_if_case1_CVal G U _ Y _ hroot hX' hY hW' hYX' hXW' hcW h hc'
  | false =>
    exact idc_only_if_case2 G U _ Y _ hroot hX' hW' hYX' hYW' hXW' hmov hcW hc'

/-- **The IDC check is sound and complete.** With the latents as roots and `X`, `Y`, `W`
observed and pairwise disjoint, the IDC check says yes exactly when `P(Y | do(X), W)` is
identifiable for every family of nonempty value types. -/
theorem idcCheck_iff (G : DAG V) (U X Y W : Finset V) (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hWO : W ⊆ Uᶜ)
    (hYX : Disjoint Y X) (hYW : Disjoint Y W) (hXW : Disjoint X W) :
    idcCheck G U X Y W = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], IdentifiableCond G α Uᶜ X Y ∅ W := by
  constructor
  · intro h α _
    exact idcCheck_sound G U X Y W hXO hY hWO hYX hYW hXW h α
  · intro h
    cases hc : idcCheck G U X Y W with
    | true => rfl
    | false => exact absurd (h (CVal U)) (idc_only_if G U X Y W hroot hXO hY hWO hYX hYW hXW hc)

/-- **The triangle for conditional effects.** With the latents as roots and `X`, `Y`, `W`
observed and pairwise disjoint, these are equivalent: the IDC check says yes;
`P(Y | do(X), W)` is identifiable for every family of nonempty value types; and
`P(Y | do(X), W)` derives, in the do-calculus, an expression without `do` that mentions only
observed variables. -/
theorem idc_triangle (G : DAG V) (U X Y W : Finset V) (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hWO : W ⊆ Uᶜ)
    (hYX : Disjoint Y X) (hYW : Disjoint Y W) (hXW : Disjoint X W) :
    List.TFAE [idcCheck G U X Y W = true,
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], IdentifiableCond G α Uᶜ X Y ∅ W,
      ∃ e : Expr V, e.DoFree ∧ e.vars ⊆ Uᶜ ∧ Derives G U (.prob Y W X) e] := by
  tfae_have 1 ↔ 2 := idcCheck_iff G U X Y W hroot hXO hY hWO hYX hYW hXW
  tfae_have 1 → 3 := idcCheck_derives G U X Y W hroot hXO hY hWO hYX hYW hXW
  tfae_have 3 → 2 := fun ⟨_, hfree, hvars, hd⟩ _ _ =>
    identifiableCond_of_derives hXO hWO hd hfree hvars
  tfae_finish

end Idc
