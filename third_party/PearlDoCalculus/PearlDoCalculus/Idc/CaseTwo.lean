/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Idc.CaseOne
public import PearlDoCalculus.Idc.SwitchSite
public import PearlDoCalculus.Idc.LemmaP
public import PearlDoCalculus.Idc.Switch

/-!
# Completeness of IDC, case 2: the condition is not identifiable

Case 2 of Part B (`docs/design-idc.md`, "Part B, step 3"): no node of `W` is movable and
the ID check fails for the condition `P(W | do X)`. Then `P(Y | do X, W)` is not
identifiable, with the value types `CVal U v = Val2 U v × (PK V → ZMod 2)`: the value of
the product models of `Hedge`, and the bits of a path channel (`idc_only_if_case2`).

**The models.** The hedge `F ⊊ F'` for `P_x(W)` gives the product models `MP … false` and
`MP … true` with `W` in the role of `Y`. The switch site (`PM.switch_site`) gives a node
`W0 ∈ W`, a value `t` of `W` and a value `y` of `W0` with the same read part. `W0` is not
movable, so it has a back-door path to some `y₀ ∈ Y` (`exists_bpath`), and the path
channel along it (`chanSpec`). The two models of this file are the switched models
(`Msw`): at `W0` the hedge value is translated by `g = t W0 − y` when the channel bit `δ`
of the parent of `W0` on the path is `1`.

**How the proof goes.**

1. *No other kernel notices the switch* (`PM.kfac_MP_shift`): the translation lives on
   coordinates of `W0` that no kernel of the product models reads. So the switched models
   have the same positive observed law (claims (E) and (P), from `marg_Msw_eq`,
   `marg_Msw_ne_zero`, `PM.marg2_eq`, `PM.pos2`, and the positive channel `joint_BN_ne_zero`).
2. *From conditional identifiability to an equation* (`cross_event`). If `P(Y | do X, W)`
   were identifiable, then for every `τ` the weight of "the bit of `y₀` is `τ` and `W` has
   the value `(t, 0)`" and the weight of "`W` has the value `(t, 0)`" would satisfy
   `E₁(τ) · P₂ = E₂(τ) · P₁`: sum the cross-multiplied equation over the values of `Y`.
3. *The weights through the switch* (`event_split`). Under `do(x)` the joint factorizes, and
   `Eᵢ(τ) = Aq 0 τ · πᵢ(0) + Aq 1 τ · πᵢ(1)`, with `πᵢ(0) = Pᵢ(W = t)`, `πᵢ(1) = Pᵢ(W = t')`
   for `t' = t[W0 := y]` and `Aq` the matrix of Lemma P.
4. *The Möbius map* (`mobius`). `E₁(0) · P₂ − E₂(0) · P₁ = det Aq · (π₁(0) π₂(1) − π₁(1) π₂(0))`.
   Lemma P makes the first factor nonzero, the switch site the second.

**Main results.** `Idc.CVal`, `Hedge.PM.kfac_MP_shift`, `Idc.joint_BN_ne_zero`,
`Idc.mobius`, `Idc.idc_only_if_case2`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Identification DoCalc
open scoped ENNReal

/-! ## The switch is not noticed by the product models -/

namespace Hedge
namespace PM

variable {V : Type*} [DecidableEq V] [Fintype V]

section unread

variable (G : DAG V) (U F F' : Finset V) (D : Data V) (X W : Finset V)

/-- **No kernel other than the one at `W0` notices a translation of the value of `W0` by
`g`**, when `g` keeps the read part: its first coordinate is `0` if `W0` is a read node. -/
theorem kfac_MP_shift {X0 Y0 : Finset V} (hH : IsHedge G U X0 Y0 F F') (hD : Good G U F F' D)
    (two : Bool) {w0 : V} (hw0W : w0 ∈ W) (hw0U : w0 ∉ U) {g : Val2 U w0}
    (hg : w0 ∈ RW G U F F' W → g.1 = 0) :
    ∀ v, v ≠ w0 → ∀ h : Assignment (α := Val2 U) (Finset.univ : Finset V),
      kfac (MP G U F F' D X W two) Finset.univ
          (Idc.shiftG (Function.update (fun u => (0 : Val2 U u)) w0 g) h) v =
        kfac (MP G U F F' D X W two) Finset.univ h v := by
  intro v hv h
  let gv := Function.update (fun u => (0 : Val2 U u)) w0 g
  have hgv : ∀ u, u ≠ w0 → gv u = 0 := fun u hu => Function.update_of_ne hu _ _
  let h' := Idc.shiftG gv h
  have hval : ∀ u, u ≠ w0 → h' ⟨u, Finset.mem_univ u⟩ = h ⟨u, Finset.mem_univ u⟩ := by
    intro u hu
    show h ⟨u, _⟩ - gv u = _
    rw [hgv u hu, sub_zero]
  rw [kfac2_eq, kfac2_eq]
  congr 1
  · -- the parity kernel
    have hlat : ∀ u, u ∈ U → (fstA U h') ⟨u, Finset.mem_univ u⟩ = (fstA U h) ⟨u, Finset.mem_univ u⟩ :=
      fun u hu => by
        show (h' ⟨u, _⟩).1 = (h ⟨u, _⟩).1
        rw [hval u (fun e => hw0U (e ▸ hu))]
    have hsb : ∀ two', v ∈ F' → v ∉ U →
        sbV G U F F' D two' (fstA U h') v = sbV G U F F' D two' (fstA U h) v := by
      intro two' hvF hvU
      unfold sbV
      have hlb : ∀ c, D.lat c ∈ U → lb U D (fstA U h') c = lb U D (fstA U h) c := fun c hc => by
        unfold lb
        rw [hlat _ hc]
      congr 1
      · congr 1
        · split_ifs with hρ
          · rfl
          · exact hlb v (hD.lat v hvF hvU hρ).1
        · refine Finset.sum_congr rfl fun c hc => ?_
          obtain ⟨hcF, hcU, hcρ, -⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hc).1
          exact hlb c (hD.lat c hcF hcU hcρ).1
      · refine Finset.sum_congr rfl fun w hw => ?_
        obtain ⟨hwF, hwU, hwR, -⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hw).1
        unfold ov
        by_cases hww : w = w0
        · have hg0 : g.1 = 0 := hg (Finset.mem_filter.mpr ⟨hww ▸ hw0W, hww ▸ hwF, hww ▸ hwU,
            hww ▸ hwR⟩)
          subst hww
          show rd (h ⟨w, _⟩ - gv w).1 0 = rd (h ⟨w, _⟩).1 0
          rw [show gv w = g from Function.update_self _ _ _, Prod.fst_sub, hg0, sub_zero]
        · show rd (h' ⟨w, _⟩).1 0 = rd (h ⟨w, _⟩).1 0
          rw [hval w hww]
    have hown : rd ((fstA U h') ⟨v, Finset.mem_univ v⟩) 0 = rd ((fstA U h) ⟨v, Finset.mem_univ v⟩) 0 := by
      show rd (h' ⟨v, _⟩).1 0 = rd (h ⟨v, _⟩).1 0
      rw [hval v hv]
    by_cases hvU : v ∈ U
    · rw [kfac_lat G U F F' D two _ hvU, kfac_lat G U F F' D two _ hvU]
    by_cases hvF : v ∈ F'
    swap
    · rw [kfac_out G U F F' D two _ hvU hvF, kfac_out G U F F' D two _ hvU hvF]
    by_cases hr : v = D.r0
    · rw [kfac_r0 G U F F' D two _ hvU hvF hr, kfac_r0 G U F F' D two _ hvU hvF hr,
        sb_read G U F F' D two hH hD _ hvF hvU, sb_read G U F F' D two hH hD _ hvF hvU,
        hsb two hvF hvU]
      exact congrArg (fun z => noise (z + _)) hown
    · rw [kfac_obs G U F F' D two _ hvU hvF hr, kfac_obs G U F F' D two _ hvU hvF hr,
        sb_read G U F F' D two hH hD _ hvF hvU, sb_read G U F F' D two hH hD _ hvF hvU,
        hsb two hvF hvU]
      exact congrArg (fun z => if z = _ then (1 : ENNReal) else 0) hown
  · -- the tail bit
    rw [etaS_eq, etaS_eq]
    have hb : ∀ u, u ≠ w0 → (h' ⟨u, Finset.mem_univ u⟩).2 = (h ⟨u, Finset.mem_univ u⟩).2 :=
      fun u hu => by rw [hval u hu]
    rw [hb v hv, show (h' ⟨v, Finset.mem_univ v⟩).1 = (h ⟨v, Finset.mem_univ v⟩).1 by
      rw [hval v hv]]
    have hsum : ∑ w ∈ TC G U X W v, (h' ⟨w, Finset.mem_univ w⟩).2 =
        ∑ w ∈ TC G U X W v, (h ⟨w, Finset.mem_univ w⟩).2 :=
      Finset.sum_congr rfl fun w hw => by
        have hwW : w ∉ W := (Finset.mem_filter.mp hw).2.2.1
        exact hb w (fun e => hwW (e ▸ hw0W))
    rw [hsum]

end unread

end PM
end Hedge

namespace Idc

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **The value types of case 2**: a value of the product models and the bits of a path
channel. -/
abbrev CVal (U : Finset V) (v : V) : Type := Hedge.PM.Val2 U v × (PK V → ZMod 2)

/-- Every law of the path channel is positive. -/
lemma BPath.law_pos {G : DAG V} {X Y W : Finset V} {w0 : V} (P : BPath G X Y W w0)
    (U : Finset V) (e : V × PK V) (x : ZMod 2) : P.law U e x ≠ 0 := by
  classical
  unfold BPath.law
  split_ifs
  · exact fair_pos x
  · exact Hedge.PM.noise_pos x
  · exact Hedge.PM.noise_pos x
  · exact fair_pos x

/-- **The path channel gives every full assignment positive weight.** -/
lemma joint_BN_ne_zero {G : DAG V} {X Y W : Finset V} {w0 : V} (P : BPath G X Y W w0)
    (U : Finset V) (p : Assignment (α := fun _ : V => PK V → ZMod 2) (Finset.univ : Finset V)) :
    (BN (chanSpec P U)).fullJoint p ≠ 0 := by
  rw [joint_BN]
  exact Finset.prod_ne_zero_iff.mpr fun e _ => P.law_pos U e _

/-! ## The Möbius map -/

/-- **The Möbius map is one to one.** If
`(x₁ a + y₁ c)(x₂ (a + b) + y₂ (c + d)) = (x₂ a + y₂ c)(x₁ (a + b) + y₁ (c + d))` with finite
values, then `(x₁ y₂ − x₂ y₁)(a d − b c) = 0`; so a nonzero determinant `a d − b c` forces
`x₁ y₂ = x₂ y₁`. -/
theorem mobius {a b c d x₁ y₁ x₂ y₂ : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) (hd : d ≠ ⊤)
    (hx₁ : x₁ ≠ ⊤) (hy₁ : y₁ ≠ ⊤) (hx₂ : x₂ ≠ ⊤) (hy₂ : y₂ ≠ ⊤)
    (hdet : a.toReal * d.toReal - b.toReal * c.toReal ≠ 0)
    (h : (x₁ * a + y₁ * c) * (x₂ * (a + b) + y₂ * (c + d)) =
      (x₂ * a + y₂ * c) * (x₁ * (a + b) + y₁ * (c + d))) :
    x₁ * y₂ = x₂ * y₁ := by
  have hr := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top hx₁ ha)
      (ENNReal.mul_ne_top hy₁ hc),
    ENNReal.toReal_add (ENNReal.mul_ne_top hx₂ ha) (ENNReal.mul_ne_top hy₂ hc),
    ENNReal.toReal_add (ENNReal.mul_ne_top hx₂ (ENNReal.add_ne_top.mpr ⟨ha, hb⟩))
      (ENNReal.mul_ne_top hy₂ (ENNReal.add_ne_top.mpr ⟨hc, hd⟩)),
    ENNReal.toReal_add (ENNReal.mul_ne_top hx₁ (ENNReal.add_ne_top.mpr ⟨ha, hb⟩))
      (ENNReal.mul_ne_top hy₁ (ENNReal.add_ne_top.mpr ⟨hc, hd⟩)),
    ENNReal.toReal_add ha hb, ENNReal.toReal_add hc hd] at hr
  have key : (x₁.toReal * y₂.toReal - x₂.toReal * y₁.toReal) *
      (a.toReal * d.toReal - b.toReal * c.toReal) = 0 := by
    linear_combination hr
  rcases mul_eq_zero.mp key with h1 | h1
  · have : (x₁ * y₂).toReal = (x₂ * y₁).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
      linarith
    exact (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top hx₁ hy₂)
      (ENNReal.mul_ne_top hx₂ hy₁)).mp this
  · exact absurd h1 hdet

/-! ## Summing over the values of `Y` -/

section sumY

variable {G : DAG V} {α : V → Type*}

/-- Restricting to a union is restricting to both parts. -/
lemma restrict_union_iff {S T : Finset V}
    (s : Assignment (α := α) (Finset.univ : Finset V)) (σ : ∀ v, α v) :
    s.restrict (Finset.subset_univ (S ∪ T)) = valuesOn σ (S ∪ T) ↔
      s.restrict (Finset.subset_univ S) = valuesOn σ S ∧
        s.restrict (Finset.subset_univ T) = valuesOn σ T := by
  constructor
  · intro h
    exact ⟨funext fun u => congrFun h ⟨u.1, Finset.mem_union_left T u.2⟩,
      funext fun u => congrFun h ⟨u.1, Finset.mem_union_right S u.2⟩⟩
  · rintro ⟨h1, h2⟩
    funext u
    rcases Finset.mem_union.mp u.2 with hu | hu
    · exact congrFun h1 ⟨u.1, hu⟩
    · exact congrFun h2 ⟨u.1, hu⟩

open Classical in
/-- **Summing `P(Y = y, W = w | do x)` over `y`**, with weights `f y`, gives the weighted
event `W = w` with weight `f` at the values on `Y`. -/
theorem tsum_doProb_Y (M : G.CausalModel α) {X Y W : Finset V}
    (x : Assignment (α := α) X) (w : Assignment (α := α) W)
    (σ : Assignment (α := α) Y → ∀ v, α v) (hσX : ∀ y, valuesOn (σ y) X = x)
    (hσY : ∀ y, valuesOn (σ y) Y = y) (hσW : ∀ y, valuesOn (σ y) W = w)
    (f : Assignment (α := α) Y → ℝ≥0∞) :
    ∑' y, f y * doProb M X (Y ∪ W) (σ y) =
      ∑' s, (doModel M X x).fullJoint s *
        (if s.restrict (Finset.subset_univ W) = w then f (s.restrict (Finset.subset_univ Y))
          else 0) := by
  have h1 : ∀ y, doProb M X (Y ∪ W) (σ y) = ∑' s, (doModel M X x).fullJoint s *
      (if s.restrict (Finset.subset_univ Y) = y ∧ s.restrict (Finset.subset_univ W) = w
        then 1 else 0) := by
    intro y
    unfold doProb CausalModel.marginal
    rw [hσX, Idc.marginal_eq_tsum]
    refine tsum_congr fun s => ?_
    rw [if_congr ((restrict_union_iff s (σ y)).trans (by rw [hσY, hσW])) rfl rfl]
  simp_rw [h1, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun s => ?_
  rw [tsum_eq_single (s.restrict (Finset.subset_univ Y))]
  · by_cases hw : s.restrict (Finset.subset_univ W) = w
    · rw [if_pos ⟨rfl, hw⟩, if_pos hw]
      ring
    · rw [if_neg (fun h => hw h.2), if_neg hw]
      ring
  · intro y hy
    rw [if_neg (fun h => hy h.1.symm)]
    ring

/-- `P(W = w | do x)` at an assignment with these values. -/
lemma doProb_W (M : G.CausalModel α) {X W : Finset V} (x : Assignment (α := α) X)
    (w : Assignment (α := α) W) (σ : ∀ v, α v) (hσX : valuesOn σ X = x)
    (hσW : valuesOn σ W = w) : doProb M X W σ = (doModel M X x).marginal W w := by
  unfold doProb
  rw [hσX, hσW]

end sumY

/-! ## Case 2 -/

/-- A weighted sum of a law with weights at most `1` is finite. -/
lemma tsum_pmf_mul_ne_top {α : Type*} (J : PMF α) (f : α → ℝ≥0∞) (hf : ∀ a, f a ≤ 1) :
    ∑' a, J a * f a ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.tsum_le_tsum fun a => mul_le_of_le_one_right (by positivity) (hf a)).trans
      J.tsum_coe.le)

/-- Two indicators multiply to the indicator of an equivalent condition, whatever the
decidability instances. -/
lemma ind_and_eq {A B C : Prop} {dA : Decidable A} {dB : Decidable B} {dC : Decidable C}
    (h : A ∧ B ↔ C) :
    (@ite ℝ≥0∞ A dA 1 0) * (@ite ℝ≥0∞ B dB 1 0) = @ite ℝ≥0∞ C dC 1 0 := by
  by_cases hA : A
  · by_cases hB : B
    · rw [if_pos hA, if_pos hB, if_pos (h.mp ⟨hA, hB⟩), one_mul]
    · rw [if_neg hB, if_neg (fun hC => hB (h.mpr hC).2), mul_zero]
  · rw [if_neg hA, if_neg (fun hC => hA (h.mpr hC).1), zero_mul]

/-- A nested indicator is the indicator of an equivalent condition, whatever the
decidability instances. -/
lemma ind_ite_eq {A B C : Prop} {dA : Decidable A} {dB : Decidable B} {dC : Decidable C}
    (h : A ∧ B ↔ C) :
    (@ite ℝ≥0∞ A dA (@ite ℝ≥0∞ B dB 1 0) 0) = @ite ℝ≥0∞ C dC 1 0 := by
  by_cases hA : A
  · rw [if_pos hA]
    by_cases hB : B
    · rw [if_pos hB, if_pos (h.mp ⟨hA, hB⟩)]
    · rw [if_neg hB, if_neg (fun hC => hB (h.mpr hC).2)]
  · rw [if_neg hA, if_neg (fun hC => hA (h.mpr hC).1)]

/-- Splitting a sum by the value of a bit. -/
lemma tsum_split_bit {α : Type*} (F : α → ℝ≥0∞) (b : α → ZMod 2) (a₀ a₁ : ℝ≥0∞) :
    ∑' p, F p * (if b p = 1 then a₁ else a₀) =
      a₀ * ∑' p, F p * (if b p = 0 then 1 else 0) +
        a₁ * ∑' p, F p * (if b p = 1 then 1 else 0) := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun p => ?_
  rcases ZMod2.eq_zero_or_eq_one (b p) with h | h <;> simp [h, mul_comm]

section events

variable {G : DAG V}

open Classical in
/-- **From conditional identifiability to an equation of weights.** If `P(Y | do X, W)` is
identifiable, two models with the same positive observed law satisfy
`E₁ · P₂(W = w) = E₂ · P₁(W = w)` under `do(x)`, where `Eᵢ` is the weight of `W = w` with a
weight `f` on the values of `Y`. -/
theorem cross_event {α : V → Type*} [∀ v, Inhabited (α v)] {U X Y W : Finset V}
    (hXO : X ⊆ Uᶜ) (hWO : W ⊆ Uᶜ) (hYX : Disjoint Y X) (hYW : Disjoint Y W)
    (hXW : Disjoint X W) (hc : IdentifiableCond G α Uᶜ X Y ∅ W)
    (M₁ M₂ : G.CausalModel α) (hM : M₁.marginal Uᶜ = M₂.marginal Uᶜ)
    (hpos : ∀ a, M₁.marginal Uᶜ a ≠ 0) (x : Assignment (α := α) X)
    (w : Assignment (α := α) W) (f : Assignment (α := α) Y → ℝ≥0∞) :
    (∑' s, (doModel M₁ X x).fullJoint s *
        (if s.restrict (Finset.subset_univ W) = w then f (s.restrict (Finset.subset_univ Y))
          else 0)) * (doModel M₂ X x).marginal W w =
      (∑' s, (doModel M₂ X x).fullJoint s *
        (if s.restrict (Finset.subset_univ W) = w then f (s.restrict (Finset.subset_univ Y))
          else 0)) * (doModel M₁ X x).marginal W w := by
  have hpos₂ : ∀ a, M₂.marginal Uᶜ a ≠ 0 := fun a => hM ▸ hpos a
  have heval := eval_eq_of_identifiableCond hXO hWO hc M₁ M₂ hM hpos
  let σ : Assignment (α := α) Y → ∀ v, α v := fun yv v =>
    if hv : v ∈ Y then yv ⟨v, hv⟩ else if hw : v ∈ W then w ⟨v, hw⟩
      else if hx : v ∈ X then x ⟨v, hx⟩ else default
  have hσX : ∀ yv, valuesOn (σ yv) X = x := fun yv => funext fun u => by
    show σ yv u.1 = x u
    simp only [σ, dif_neg (Finset.disjoint_right.mp hYX u.2),
      dif_neg (Finset.disjoint_left.mp hXW u.2), dif_pos u.2]
  have hσY : ∀ yv, valuesOn (σ yv) Y = yv := fun yv => funext fun u => by
    show σ yv u.1 = yv u
    simp only [σ, dif_pos u.2]
  have hσW : ∀ yv, valuesOn (σ yv) W = w := fun yv => funext fun u => by
    show σ yv u.1 = w u
    simp only [σ, dif_neg (Finset.disjoint_right.mp hYW u.2), dif_pos u.2]
  have hcr : ∀ yv, doProb M₁ X (Y ∪ W) (σ yv) * (doModel M₂ X x).marginal W w =
      doProb M₂ X (Y ∪ W) (σ yv) * (doModel M₁ X x).marginal W w := by
    intro yv
    have e := congrFun heval (σ yv)
    rw [eval_prob, eval_prob, ENNReal.div_eq_div_iff (doProb_ne_zero _ U hpos₂ hXO hWO _)
      (doProb_ne_top _ X W _) (doProb_ne_zero _ U hpos hXO hWO _) (doProb_ne_top _ X W _),
      doProb_W _ x w _ (hσX yv) (hσW yv), doProb_W _ x w _ (hσX yv) (hσW yv)] at e
    rw [mul_comm, e, mul_comm]
  rw [← tsum_doProb_Y M₁ x w σ hσX hσY hσW f, ← tsum_doProb_Y M₂ x w σ hσX hσY hσW f,
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun yv => ?_
  rw [mul_assoc, mul_assoc, hcr yv]

end events

section switchEvent

variable {G : DAG V} {β γ : V → Type} [∀ v, AddCommGroup (β v)] {w0 u0 : V}
  (rd : γ u0 → ZMod 2) (gv : ∀ v, β v)

open Classical in
/-- **An event through the switch, split by the switch bit.** Under `do(x)`, the weight of
"hedge part `t` and channel part `o'` on `W`, and `R` on the channel" is
`P_A(W = t) · a₀ + P_A(W = t') · a₁`, where `t'` is `t` with the switch undone and `a_d` is
the weight of the channel event with switch bit `d`. -/
theorem event_split {X W : Finset V} (A : G.CausalModel β) (B : G.CausalModel γ)
    (x : Assignment (α := fun v => β v × γ v) X)
    (hJ : ∀ s, (doModel (Msw A B u0 rd gv) X x).fullJoint s =
      (doModel A X (fun u => (x u).1)).fullJoint (undo rd gv s) *
        (doModel B X (fun u => (x u).2)).fullJoint (sndS s))
    (t t' : Assignment (α := β) W)
    (hundo : ∀ p, undoOn rd gv t p = if dS rd p = 1 then t' else t)
    (o' : Assignment (α := γ) W) (R : Assignment (α := γ) (Finset.univ : Finset V) → Prop) :
    ∑' s, (doModel (Msw A B u0 rd gv) X x).fullJoint s *
        (if (fstS s).restrict (Finset.subset_univ W) = t ∧
          (sndS s).restrict (Finset.subset_univ W) = o' ∧ R (sndS s) then 1 else 0) =
      (doModel A X (fun u => (x u).1)).marginal W t *
          ∑' p, (doModel B X (fun u => (x u).2)).fullJoint p *
            (if p.restrict (Finset.subset_univ W) = o' ∧ R p then 1 else 0) *
              (if dS rd p = 0 then 1 else 0) +
        (doModel A X (fun u => (x u).1)).marginal W t' *
          ∑' p, (doModel B X (fun u => (x u).2)).fullJoint p *
            (if p.restrict (Finset.subset_univ W) = o' ∧ R p then 1 else 0) *
              (if dS rd p = 1 then 1 else 0) := by
  rw [event_Msw rd gv _ _ _ hJ t o' R]
  have hm : ∀ p, (∑' h, (doModel A X (fun u => (x u).1)).fullJoint h *
      (if h.restrict (Finset.subset_univ W) = undoOn rd gv t p then 1 else 0)) =
      (if dS rd p = 1 then (doModel A X (fun u => (x u).1)).marginal W t'
        else (doModel A X (fun u => (x u).1)).marginal W t) := by
    intro p
    unfold CausalModel.marginal
    rw [marginal_eq_tsum, marginal_eq_tsum, hundo p]
    split_ifs <;> rfl
  simp_rw [hm]
  exact tsum_split_bit _ (dS rd) _ _

end switchEvent

open Hedge Hedge.PM in
/-- **Completeness of IDC, case 2.** With the latents as roots, `X`, `Y`, `W` observed and
pairwise disjoint: if no node of `W` is movable and the ID check fails for the condition
`P(W | do X)`, then `P(Y | do X, W)` is not identifiable, with the value types `CVal U`. -/
theorem idc_only_if_case2 (G : DAG V) (U X Y W : Finset V)
    (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hXO : X ⊆ Uᶜ) (hWO : W ⊆ Uᶜ)
    (hYX : Disjoint Y X) (hYW : Disjoint Y W) (hXW : Disjoint X W)
    (hmov : ∀ w, ¬ Movable G X Y ∅ W w) (hW : IdAlgo.idCheck G U X W = false) :
    ¬ IdentifiableCond G (CVal U) Uᶜ X Y ∅ W := by
  classical
  intro hc
  have hXU : ∀ v ∈ X, v ∉ U := fun v hv => Finset.mem_compl.mp (hXO hv)
  have hWU : ∀ v ∈ W, v ∉ U := fun v hv => Finset.mem_compl.mp (hWO hv)
  have hWX : ∀ w ∈ W, w ∉ X := fun w hw hx => Finset.disjoint_left.mp hXW hx hw
  obtain ⟨F, F', hH⟩ := idCheck_false_hedge G U X W hXO hW
  obtain ⟨D, dd, hD, ⟨T⟩, ⟨T'⟩⟩ := hedge_data G U hH hroot
  let xβ : Assignment (α := Val2 U) X := fun _ => 0
  obtain ⟨w0, t, y, hrd, hcross⟩ := switch_site G U F F' D X W hH hD hroot hXU hWU hWX T T' xβ
  obtain ⟨P⟩ := exists_bpath G X Y W w0.2 hYX hYW hXW (hmov w0.1)
  have hw0U : w0.1 ∉ U := hWU _ w0.2
  have hw0X : w0.1 ∉ X := hWX _ w0.2
  have hk := P.hk
  -- the switch: translate `W0` by `g = t W0 − y` when the bit `δ` is `1`
  let g : Val2 U w0.1 := t w0 - y
  let gv : ∀ u, Val2 U u := Function.update (fun u => (0 : Val2 U u)) w0.1 g
  have hgv : ∀ v, v ≠ w0.1 → gv v = 0 := fun v hv => Function.update_of_ne hv _ _
  have hg : w0.1 ∈ RW G U F F' W → g.1 = 0 := by
    intro hR
    have h1 := hrd
    unfold rdW at h1
    rw [if_pos hR, if_pos hR] at h1
    have : y.1 = (t w0).1 := (obs_ext hw0U _ _).mpr h1
    show (t w0 - y).1 = 0
    rw [Prod.fst_sub, this, sub_self]
  have hu0 : G.edge (P.v (P.k - 1)) w0.1 := by
    have e := P.fwd (P.k - 1) (by omega) P.last
    rwa [show P.k - 1 + 1 = P.k by omega, P.stop] at e
  let rd : (PK V → ZMod 2) → ZMod 2 := fun c => c (P.πc (P.k - 1)).2
  let B := BN (chanSpec P U)
  have hA : ∀ two : Bool, ∀ v, v ≠ w0.1 → ∀ h,
      kfac (MP G U F F' D X W two) Finset.univ (shiftG gv h) v =
        kfac (MP G U F F' D X W two) Finset.univ h v :=
    fun two => kfac_MP_shift G U F F' D X W hH hD two w0.2 hw0U hg
  let M : Bool → G.CausalModel (fun v => Val2 U v × (PK V → ZMod 2)) := fun two =>
    Msw (β := Val2 U) (γ := fun _ => PK V → ZMod 2) (MP G U F F' D X W two) B
      (P.v (P.k - 1)) rd gv
  -- (E) and (P)
  have hM : (M false).marginal Uᶜ = (M true).marginal Uᶜ :=
    marg_Msw_eq (β := Val2 U) (γ := fun _ => PK V → ZMod 2) rd gv
      (MP G U F F' D X W false) (MP G U F F' D X W true) B
      (joint_Msw (β := Val2 U) (γ := fun _ => PK V → ZMod 2) (A := MP G U F F' D X W false) (B := B)
        rd hu0 hgv (hA false))
      (joint_Msw (β := Val2 U) (γ := fun _ => PK V → ZMod 2) (A := MP G U F F' D X W true) (B := B)
        rd hu0 hgv (hA true))
      (marg2_eq G U F F' D X W hH hD hroot T (fun v hv => Finset.mem_compl.mp hv))
  have hpos : ∀ a, (M false).marginal Uᶜ a ≠ 0 :=
    marg_Msw_ne_zero (β := Val2 U) (γ := fun _ => PK V → ZMod 2) rd gv
      (MP G U F F' D X W false) B
      (joint_Msw (β := Val2 U) (γ := fun _ => PK V → ZMod 2) (A := MP G U F F' D X W false) (B := B)
        rd hu0 hgv (hA false))
      (pos2 G U F F' D X W hH hD T' (fun v hv => Finset.mem_compl.mp hv)) (joint_BN_ne_zero P U)
  have hpos2 : ∀ a, (M true).marginal Uᶜ a ≠ 0 := fun a => hM ▸ hpos a
  -- the intervention, the value of `W`, and the bit of `y₀`
  let x : Assignment (α := CVal U) X := fun u => (xβ u, 0)
  let wst : Assignment (α := CVal U) W := fun u => (t u, 0)
  let bitY : Assignment (α := CVal U) Y → ZMod 2 := fun yv => (yv ⟨P.v 0, P.start⟩).2 (P.πc 0).2
  let t' := Function.update t w0 y
  have hundo : ∀ p : Assignment (α := fun _ : V => PK V → ZMod 2) (Finset.univ : Finset V),
      undoOn (γ := fun _ => PK V → ZMod 2) (u0 := P.v (P.k - 1)) rd gv t p =
        if dS (γ := fun _ => PK V → ZMod 2) (u0 := P.v (P.k - 1)) rd p = 1 then t' else t := by
    intro p
    funext u
    unfold undoOn
    by_cases hd : dS (γ := fun _ => PK V → ZMod 2) (u0 := P.v (P.k - 1)) rd p = 1
    · rw [if_pos hd, if_pos hd]
      by_cases hu : u = w0
      · subst hu
        show t u - gv u.1 = Function.update t u y u
        rw [Function.update_self, show gv u.1 = g from Function.update_self _ _ _]
        exact sub_sub_cancel _ _
      · have hu' : u.1 ≠ w0.1 := fun e => hu (Subtype.ext e)
        rw [hgv u.1 hu', sub_zero]
        exact (Function.update_of_ne hu _ _).symm
    · rw [if_neg hd, if_neg hd, sub_zero]
  -- the matrix of Lemma P
  let Aq : ZMod 2 → ZMod 2 → ℝ≥0∞ := fun d0 τ =>
    ∑' p, (doModel B X (fun _ => (0 : PK V → ZMod 2))).fullJoint p *
      (if pv p (P.πc (P.k - 1)) = d0 ∧ pv p (P.πc 0) = τ ∧
        ∀ w ∈ W, p ⟨w, Finset.mem_univ w⟩ = 0 then 1 else 0)
  -- the event weights of the two models
  have hEv : ∀ (two : Bool) (τ : ZMod 2),
      (∑' s, (doModel (M two) X x).fullJoint s *
        (if s.restrict (Finset.subset_univ W) = wst then
          (if bitY (s.restrict (Finset.subset_univ Y)) = τ then 1 else 0) else 0)) =
      (doModel (MP G U F F' D X W two) X (fun u => (x u).1)).marginal W t * Aq 0 τ +
        (doModel (MP G U F F' D X W two) X (fun u => (x u).1)).marginal W t' * Aq 1 τ := by
    intro two τ
    refine Eq.trans ?_ ((event_split (β := Val2 U) (γ := fun _ => PK V → ZMod 2) rd gv
      (MP G U F F' D X W two) B x
      (joint_do_Msw (β := Val2 U) (γ := fun _ => PK V → ZMod 2) (A := MP G U F F' D X W two)
        (B := B) rd hu0 hgv (hA two) hw0X x) t t' hundo
      (fun _ => (0 : PK V → ZMod 2))
      (fun p => p ⟨P.v 0, Finset.mem_univ _⟩ (P.πc 0).2 = τ)).trans ?_)
    · refine tsum_congr fun s => ?_
      congr 1
      refine ind_ite_eq ⟨fun ⟨hw, hb⟩ => ?_, fun ⟨h1, h2, hb⟩ => ⟨?_, hb⟩⟩
      · exact ⟨funext fun u => congrArg Prod.fst (congrFun hw u),
          funext fun u => congrArg Prod.snd (congrFun hw u), hb⟩
      · exact funext fun u => Prod.ext (congrFun h1 u) (congrFun h2 u)
    · congr 1 <;> congr 1 <;> refine tsum_congr fun p => ?_ <;> rw [mul_assoc] <;> congr 1 <;>
        exact ind_and_eq ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h3, h2, fun w hw => congrFun h1 ⟨w, hw⟩⟩,
          fun ⟨h3, h2, h1⟩ => ⟨⟨funext fun u => h1 u.1 u.2, h2⟩, h3⟩⟩
  -- the weight of `W = (t, 0)`
  have hPW : ∀ two : Bool, (doModel (M two) X x).marginal W wst =
      (doModel (MP G U F F' D X W two) X (fun u => (x u).1)).marginal W t * (Aq 0 0 + Aq 0 1) +
        (doModel (MP G U F F' D X W two) X (fun u => (x u).1)).marginal W t' * (Aq 1 0 + Aq 1 1) := by
    intro two
    have e : (doModel (M two) X x).marginal W wst =
        (∑' s, (doModel (M two) X x).fullJoint s *
          (if s.restrict (Finset.subset_univ W) = wst then
            (if bitY (s.restrict (Finset.subset_univ Y)) = 0 then 1 else 0) else 0)) +
        (∑' s, (doModel (M two) X x).fullJoint s *
          (if s.restrict (Finset.subset_univ W) = wst then
            (if bitY (s.restrict (Finset.subset_univ Y)) = 1 then 1 else 0) else 0)) := by
      unfold CausalModel.marginal
      rw [marginal_eq_tsum, ← ENNReal.tsum_add]
      refine tsum_congr fun s => ?_
      rw [← mul_add]
      congr 1
      by_cases hw : s.restrict (Finset.subset_univ W) = wst
      · rw [if_pos hw, if_pos hw, if_pos hw]
        rcases ZMod2.eq_zero_or_eq_one (bitY (s.restrict (Finset.subset_univ Y))) with h | h <;>
          simp [h]
      · rw [if_neg hw, if_neg hw, if_neg hw, add_zero]
    rw [e, hEv, hEv]
    ring
  -- conditional identifiability gives one equation, and the Möbius map rules it out
  have e0 := cross_event hXO hWO hYX hYW hXW hc (M false) (M true) hM hpos x wst
    (fun yv => if bitY yv = 0 then 1 else 0)
  have hite : ∀ two : Bool, (∑' s, (doModel (M two) X x).fullJoint s *
      (if s.restrict (Finset.subset_univ W) = wst then
        (fun yv => if bitY yv = (0 : ZMod 2) then (1 : ℝ≥0∞) else 0)
          (s.restrict (Finset.subset_univ Y)) else 0)) =
      (doModel (MP G U F F' D X W two) X (fun u => (x u).1)).marginal W t * Aq 0 0 +
        (doModel (MP G U F F' D X W two) X (fun u => (x u).1)).marginal W t' * Aq 1 0 := fun two => hEv two 0
  rw [hite, hite, hPW, hPW] at e0
  have hfin : ∀ d0 τ, Aq d0 τ ≠ ⊤ := fun d0 τ => tsum_pmf_mul_ne_top _ _ fun p => by
    split_ifs <;> simp
  have hdet := lemmaP P U hroot (Finset.disjoint_left.mpr hWX) (fun _ => (0 : PK V → ZMod 2))
  exact hcross (mobius (hfin 0 0) (hfin 0 1) (hfin 1 0) (hfin 1 1) (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) hdet e0)

end Idc
