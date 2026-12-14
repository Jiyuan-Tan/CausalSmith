/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Idc.BitNet

/-!
# The switch: coupling a model to a channel at one node

Case 2 of the completeness of IDC (`docs/design-idc.md`, "Part B, step 3", step 6) builds
its two models from the hedge models and the path channel: at the node `W0` the value of
the hedge model is translated by `δ · g`, where `δ` is a bit of the channel at a parent of
`W0`. This file does that construction for any model `A` (the hedge side, values `β v`
with an addition) and any model `B` (the channel side, values `γ v`), and proves the
facts that case 2 needs.

**The model** (`Msw`). The value of `v` is a pair `(h, c) ∈ β v × γ v`. The kernel draws
`h` from `A` and `c` from `B`, each from the matching coordinates of the parents; at `W0`
it then adds `g` to `h` when the bit `rd` of the channel value of the parent `u₀` is `1`.
The translation `gv` is `0` away from `W0`.

**How.**

1. *The joint factorizes* (`joint_Msw`, `joint_do_Msw`). If no kernel of `A` other than the
   one at `W0` notices a translation of the value of `W0` by `g` (`hA`), the joint weight
   of `Msw` at `s` is the joint weight of `A` at `s` with the switch undone (`undo s`),
   times the joint weight of `B` at the channel part of `s`; the same under `do(x)`, when
   `W0 ∉ X`.
2. *Pairs* (`swE`). Applying the switch is a bijection between pairs `(h, p)` of full
   assignments and full assignments of `Msw`, so a sum over the latter is a double sum
   (`tsum_swE`).
3. *The observed law* (`marg_Msw`, `marg_Msw_eq`, `marg_Msw_ne_zero`). The marginal on a
   set `O ∋ W0` is a sum over the channel `p` of `B(p)` times the marginal of `A` at the
   hedge part with the switch undone. So two models `A₁`, `A₂` with the same marginal on
   `O` give switched models with the same marginal on `O`, and a positive marginal of `A`
   with a channel of positive weight gives a positive one.
4. *Events under `do(x)`* (`event_do_Msw`). The weight of the event "hedge part `w` on `S`,
   channel part `w'` on `S`, and a condition `R` on the channel" is a sum over the channel
   of its weight times the marginal of `A` at `w` with the switch undone.

**Main results.** `Idc.Msw`, `Idc.joint_Msw`, `Idc.joint_do_Msw`, `Idc.tsum_swE`,
`Idc.marg_Msw_eq`, `Idc.marg_Msw_ne_zero`, `Idc.event_do_Msw`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus
open scoped ENNReal

namespace Idc

variable {V : Type*} [DecidableEq V] [Fintype V] {G : DAG V}
variable {β γ : V → Type} [∀ v, AddCommGroup (β v)]

section construction

variable (A : G.CausalModel β) (B : G.CausalModel γ) (w0 u0 : V) (rd : γ u0 → ZMod 2)
  (gv : ∀ v, β v)

/-- The translation at `v`, read from the channel values of the parents: `gv v` when the
bit `rd` of the parent `u₀` is `1`. -/
noncomputable def swSh (v : V) (pa2 : ∀ u : {u // u ∈ G.parents v}, γ u.1) : β v :=
  if hp : u0 ∈ G.parents v then (if rd (pa2 ⟨u0, hp⟩) = 1 then gv v else 0) else 0

/-- The kernel of the switched model. -/
noncomputable def kernSw (v : V) (pa : ∀ u : {u // u ∈ G.parents v}, β u.1 × γ u.1) :
    PMF (β v × γ v) :=
  (A.kernel v (fun u => (pa u).1)).bind fun h =>
    (B.kernel v (fun u => (pa u).2)).map fun c =>
      (h + swSh u0 rd gv v (fun u => (pa u).2), c)

/-- **The switched model.** -/
noncomputable def Msw : G.CausalModel (fun v => β v × γ v) where
  fin := fun v => @instFintypeProd _ _ (A.fin v) (B.fin v)
  deq := fun v => @instDecidableEqProd _ _ (A.deq v) (B.deq v)
  kernel := kernSw A B u0 rd gv

/-- The kernel of the switched model is the product of the kernel of `A` at the value with
the switch undone and the kernel of `B`. -/
lemma kernSw_apply (v : V) (pa : ∀ u : {u // u ∈ G.parents v}, β u.1 × γ u.1)
    (z : β v × γ v) :
    kernSw A B u0 rd gv v pa z =
      A.kernel v (fun u => (pa u).1) (z.1 - swSh u0 rd gv v (fun u => (pa u).2)) *
        B.kernel v (fun u => (pa u).2) z.2 := by
  classical
  unfold kernSw
  rw [PMF.bind_apply, tsum_eq_single (z.1 - swSh u0 rd gv v (fun u => (pa u).2))]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single z.2]
    · rw [if_pos]
      exact Prod.ext (by simp) rfl
    · intro c hc
      rw [if_neg]
      intro h
      exact hc (congrArg Prod.snd h).symm
  · intro h hh
    have h0 : ((B.kernel v (fun u => (pa u).2)).map fun c =>
        (h + swSh u0 rd gv v (fun u => (pa u).2), c)) z = 0 := by
      rw [PMF.map_apply]
      apply ENNReal.tsum_eq_zero.mpr
      intro c
      rw [if_neg]
      intro e
      apply hh
      rw [congrArg Prod.fst e]
      simp
    rw [h0, mul_zero]

end construction

section joint

variable (A : G.CausalModel β) (B : G.CausalModel γ) {w0 u0 : V} (rd : γ u0 → ZMod 2)
  (gv : ∀ v, β v)

/-- The hedge part of a full assignment of the switched model. -/
def fstS (s : Assignment (α := fun v => β v × γ v) (Finset.univ : Finset V)) :
    Assignment (α := β) (Finset.univ : Finset V) := fun u => (s u).1

/-- The channel part of a full assignment of the switched model. -/
def sndS (s : Assignment (α := fun v => β v × γ v) (Finset.univ : Finset V)) :
    Assignment (α := γ) (Finset.univ : Finset V) := fun u => (s u).2

/-- The switch bit of a channel assignment. -/
noncomputable def dS (p : Assignment (α := γ) (Finset.univ : Finset V)) : ZMod 2 :=
  rd (p ⟨u0, Finset.mem_univ u0⟩)

/-- The hedge part with the switch undone. -/
noncomputable def undo (s : Assignment (α := fun v => β v × γ v) (Finset.univ : Finset V)) :
    Assignment (α := β) (Finset.univ : Finset V) :=
  fun u => (s u).1 - (if dS rd (sndS s) = 1 then gv u.1 else 0)

/-- A translation of the value of `W0` by `g`, written for a full assignment of `A`. -/
def shiftG (h : Assignment (α := β) (Finset.univ : Finset V)) :
    Assignment (α := β) (Finset.univ : Finset V) := fun u => h u - gv u.1

variable {A B gv}

/-- **The joint weight factorizes**, when the translation lives at `W0` only, `u₀` is a
parent of `W0`, and no kernel of `A` other than the one at `W0` notices it. -/
theorem kfac_Msw (hu0 : G.edge u0 w0) (hgv : ∀ v, v ≠ w0 → gv v = 0)
    (hA : ∀ v, v ≠ w0 → ∀ h, kfac A Finset.univ (shiftG gv h) v = kfac A Finset.univ h v)
    (s : Assignment (α := fun v => β v × γ v) (Finset.univ : Finset V)) (v : V) :
    kfac (Msw A B u0 rd gv) Finset.univ s v =
      kfac A Finset.univ (undo rd gv s) v * kfac B Finset.univ (sndS s) v := by
  classical
  rw [kfac_univ, kfac_univ, kfac_univ]
  show kernSw A B u0 rd gv v _ _ = _
  rw [kernSw_apply]
  congr 1
  by_cases hv : v = w0
  · subst hv
    have hpar : (undo rd gv s).restrict (Finset.subset_univ (G.parents v)) =
        fun u => (s.restrict (Finset.subset_univ (G.parents v)) u).1 := by
      funext u
      have hne : u.1 ≠ v := fun e => by
        have := G.rank_strict_mono _ _ (DAG.mem_parents.mp u.2)
        rw [e] at this
        exact lt_irrefl _ this
      show (s ⟨u.1, _⟩).1 - (if dS rd (sndS s) = 1 then gv u.1 else 0) = (s ⟨u.1, _⟩).1
      rw [hgv u.1 hne]
      simp
    rw [hpar]
    congr 1
    unfold swSh
    rw [dif_pos (DAG.mem_parents.mpr hu0)]
    rfl
  · have hsw : swSh u0 rd gv v (fun u => (s.restrict (Finset.subset_univ (G.parents v)) u).2) =
        0 := by
      unfold swSh
      rw [hgv v hv]
      split_ifs <;> rfl
    rw [hsw, sub_zero]
    have hund : ∀ s', (undo rd gv s') = if dS rd (sndS s') = 1 then shiftG gv (fstS s')
        else fstS s' := by
      intro s'
      split_ifs with hd
      · funext u
        show (s' u).1 - (if dS rd (sndS s') = 1 then gv u.1 else 0) = (s' u).1 - gv u.1
        rw [if_pos hd]
      · funext u
        show (s' u).1 - (if dS rd (sndS s') = 1 then gv u.1 else 0) = (s' u).1
        rw [if_neg hd, sub_zero]
    have e : kfac A Finset.univ (undo rd gv s) v = kfac A Finset.univ (fstS s) v := by
      rw [hund]
      split_ifs
      · exact hA v hv _
      · rfl
    rw [kfac_univ, kfac_univ] at e
    exact e.symm

/-- **The joint weight of the switched model.** -/
theorem joint_Msw (hu0 : G.edge u0 w0) (hgv : ∀ v, v ≠ w0 → gv v = 0)
    (hA : ∀ v, v ≠ w0 → ∀ h, kfac A Finset.univ (shiftG gv h) v = kfac A Finset.univ h v)
    (s : Assignment (α := fun v => β v × γ v) (Finset.univ : Finset V)) :
    (Msw A B u0 rd gv).fullJoint s = A.fullJoint (undo rd gv s) * B.fullJoint (sndS s) := by
  rw [fullJoint_apply_prod, fullJoint_apply_prod, fullJoint_apply_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => kfac_Msw rd hu0 hgv hA s v

/-- **The joint weight of the switched model under `do(x)`**, for `W0 ∉ X`. -/
theorem joint_do_Msw (hu0 : G.edge u0 w0) (hgv : ∀ v, v ≠ w0 → gv v = 0)
    (hA : ∀ v, v ≠ w0 → ∀ h, kfac A Finset.univ (shiftG gv h) v = kfac A Finset.univ h v)
    {X : Finset V} (hw0X : w0 ∉ X) (x : Assignment (α := fun v => β v × γ v) X)
    (s : Assignment (α := fun v => β v × γ v) (Finset.univ : Finset V)) :
    (doModel (Msw A B u0 rd gv) X x).fullJoint s =
      (doModel A X (fun u => (x u).1)).fullJoint (undo rd gv s) *
        (doModel B X (fun u => (x u).2)).fullJoint (sndS s) := by
  rw [fullJoint_apply_prod, fullJoint_apply_prod, fullJoint_apply_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [kfac_doModel, kfac_doModel, kfac_doModel]
  by_cases hv : v ∈ X
  · rw [dif_pos hv, dif_pos hv, dif_pos hv]
    have hvw : v ≠ w0 := fun e => hw0X (e ▸ hv)
    have hu : undo rd gv s ⟨v, Finset.mem_univ v⟩ = (s ⟨v, Finset.mem_univ v⟩).1 := by
      show (s ⟨v, _⟩).1 - (if dS rd (sndS s) = 1 then gv v else 0) = _
      rw [hgv v hvw]
      simp
    rw [hu]
    by_cases h1 : (s ⟨v, Finset.mem_univ v⟩).1 = (x ⟨v, hv⟩).1
    · by_cases h2 : (s ⟨v, Finset.mem_univ v⟩).2 = (x ⟨v, hv⟩).2
      · have h3 : s ⟨v, Finset.mem_univ v⟩ = x ⟨v, hv⟩ := Prod.ext h1 h2
        simp [sndS, h3]
      · have h3 : s ⟨v, Finset.mem_univ v⟩ ≠ x ⟨v, hv⟩ := fun e => h2 (congrArg Prod.snd e)
        simp [sndS, h2, h3]
    · have h3 : s ⟨v, Finset.mem_univ v⟩ ≠ x ⟨v, hv⟩ := fun e => h1 (congrArg Prod.fst e)
      simp [sndS, h1, h3]
  · rw [dif_neg hv, dif_neg hv, dif_neg hv]
    exact kfac_Msw rd hu0 hgv hA s v

end joint

/-! ## The switched model without a switch -/

section noswitch

variable (A : G.CausalModel β) (B : G.CausalModel γ) {u0 : V} (rd : γ u0 → ZMod 2)

/-- With the translation `0` there is no switch: the kernel factor is the product of the
two factors. -/
theorem kfac_Msw0 (s : Assignment (α := fun v => β v × γ v) (Finset.univ : Finset V)) (v : V) :
    kfac (Msw A B u0 rd (fun _ => 0)) Finset.univ s v =
      kfac A Finset.univ (undo rd (fun _ => 0) s) v * kfac B Finset.univ (sndS s) v := by
  classical
  rw [kfac_univ, kfac_univ, kfac_univ]
  show kernSw A B u0 rd (fun _ => 0) v _ _ = _
  rw [kernSw_apply]
  have hsw : ∀ pa2 : (∀ u : {u // u ∈ G.parents v}, γ u.1),
      swSh u0 rd (fun w => (0 : β w)) v pa2 = 0 := fun pa2 => by
    unfold swSh
    split_ifs <;> rfl
  have hu : undo rd (fun _ => 0) s = fstS s := funext fun u => by
    show (s u).1 - (if dS rd (sndS s) = 1 then (0 : β u.1) else 0) = (s u).1
    split_ifs <;> simp
  rw [hsw, sub_zero, hu]
  rfl

/-- The joint weight without a switch. -/
theorem joint_Msw0 (s : Assignment (α := fun v => β v × γ v) (Finset.univ : Finset V)) :
    (Msw A B u0 rd (fun _ => 0)).fullJoint s =
      A.fullJoint (undo rd (fun _ => 0) s) * B.fullJoint (sndS s) := by
  rw [fullJoint_apply_prod, fullJoint_apply_prod, fullJoint_apply_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => kfac_Msw0 A B rd s v

/-- The joint weight without a switch, under `do(x)`. -/
theorem joint_do_Msw0 {X : Finset V} (x : Assignment (α := fun v => β v × γ v) X)
    (s : Assignment (α := fun v => β v × γ v) (Finset.univ : Finset V)) :
    (doModel (Msw A B u0 rd (fun _ => 0)) X x).fullJoint s =
      (doModel A X (fun u => (x u).1)).fullJoint (undo rd (fun _ => 0) s) *
        (doModel B X (fun u => (x u).2)).fullJoint (sndS s) := by
  rw [fullJoint_apply_prod, fullJoint_apply_prod, fullJoint_apply_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [kfac_doModel, kfac_doModel, kfac_doModel]
  by_cases hv : v ∈ X
  · rw [dif_pos hv, dif_pos hv, dif_pos hv]
    have hu : undo rd (fun _ => 0) s ⟨v, Finset.mem_univ v⟩ = (s ⟨v, Finset.mem_univ v⟩).1 := by
      show (s ⟨v, _⟩).1 - (if dS rd (sndS s) = 1 then (0 : β v) else 0) = _
      split_ifs <;> simp
    rw [hu]
    by_cases h1 : (s ⟨v, Finset.mem_univ v⟩).1 = (x ⟨v, hv⟩).1
    · by_cases h2 : (s ⟨v, Finset.mem_univ v⟩).2 = (x ⟨v, hv⟩).2
      · have h3 : s ⟨v, Finset.mem_univ v⟩ = x ⟨v, hv⟩ := Prod.ext h1 h2
        simp [sndS, h3]
      · have h3 : s ⟨v, Finset.mem_univ v⟩ ≠ x ⟨v, hv⟩ := fun e => h2 (congrArg Prod.snd e)
        simp [sndS, h2, h3]
    · have h3 : s ⟨v, Finset.mem_univ v⟩ ≠ x ⟨v, hv⟩ := fun e => h1 (congrArg Prod.fst e)
      simp [sndS, h1, h3]
  · rw [dif_neg hv, dif_neg hv, dif_neg hv]
    exact kfac_Msw0 A B rd s v

end noswitch

/-! ## Pairs of assignments -/

section pairs

variable {u0 : V} (rd : γ u0 → ZMod 2) (gv : ∀ v, β v)

/-- **The switch as a bijection** from pairs `(h, p)` to full assignments of the switched
model: the channel part is `p`, the hedge part is `h` with the switch applied. -/
noncomputable def swE : Assignment (α := β) (Finset.univ : Finset V) ×
    Assignment (α := γ) (Finset.univ : Finset V) ≃
    Assignment (α := fun v => β v × γ v) (Finset.univ : Finset V) where
  toFun hp := fun u => (hp.1 u + (if dS rd hp.2 = 1 then gv u.1 else 0), hp.2 u)
  invFun s := (undo rd gv s, sndS s)
  left_inv hp := by
    obtain ⟨h, p⟩ := hp
    refine Prod.ext ?_ rfl
    funext u
    show h u + (if dS rd p = 1 then gv u.1 else 0) - (if dS rd p = 1 then gv u.1 else 0) = h u
    simp
  right_inv s := by
    funext u
    refine Prod.ext ?_ rfl
    show (s u).1 - (if dS rd (sndS s) = 1 then gv u.1 else 0) +
      (if dS rd (sndS s) = 1 then gv u.1 else 0) = (s u).1
    simp

omit [DecidableEq V] in
/-- The switch undone after the switch applied. -/
lemma undo_swE (h : Assignment (α := β) (Finset.univ : Finset V))
    (p : Assignment (α := γ) (Finset.univ : Finset V)) :
    undo rd gv (swE rd gv (h, p)) = h :=
  congrArg Prod.fst ((swE rd gv).left_inv (h, p))

omit [DecidableEq V] in
/-- The channel part of the switch applied. -/
lemma sndS_swE (h : Assignment (α := β) (Finset.univ : Finset V))
    (p : Assignment (α := γ) (Finset.univ : Finset V)) :
    sndS (swE rd gv (h, p)) = p := rfl

omit [DecidableEq V] in
/-- **A sum over full assignments of the switched model is a double sum.** -/
theorem tsum_swE (F : Assignment (α := fun v => β v × γ v) (Finset.univ : Finset V) → ℝ≥0∞) :
    ∑' s, F s = ∑' p, ∑' h, F (swE rd gv (h, p)) := by
  rw [← (swE rd gv).tsum_eq F, ENNReal.tsum_prod']
  exact ENNReal.tsum_comm

end pairs

/-! ## The observed law and events -/

section laws

variable {u0 w0 : V} (rd : γ u0 → ZMod 2) (gv : ∀ v, β v)

/-- The values on `S` of the hedge part with the switch of `p` undone. -/
noncomputable def undoOn {S : Finset V} (o : Assignment (α := β) S)
    (p : Assignment (α := γ) (Finset.univ : Finset V)) : Assignment (α := β) S :=
  fun u => o u - (if dS rd p = 1 then gv u.1 else 0)

omit [DecidableEq V] in
open Classical in
/-- **A weighted event of the switched model**, as a sum over the channel. -/
theorem event_Msw {S : Finset V} (J : Assignment (α := fun v => β v × γ v)
      (Finset.univ : Finset V) → ℝ≥0∞) (JA : Assignment (α := β) (Finset.univ : Finset V) → ℝ≥0∞)
    (JB : Assignment (α := γ) (Finset.univ : Finset V) → ℝ≥0∞)
    (hJ : ∀ s, J s = JA (undo rd gv s) * JB (sndS s))
    (o : Assignment (α := β) S) (o' : Assignment (α := γ) S)
    (R : Assignment (α := γ) (Finset.univ : Finset V) → Prop) :
    ∑' s, J s * (if (fstS s).restrict (Finset.subset_univ S) = o ∧
        (sndS s).restrict (Finset.subset_univ S) = o' ∧ R (sndS s) then 1 else 0) =
      ∑' p, JB p * (if p.restrict (Finset.subset_univ S) = o' ∧ R p then 1 else 0) *
        ∑' h, JA h * (if h.restrict (Finset.subset_univ S) = undoOn rd gv o p then 1 else 0) := by
  classical
  rw [tsum_swE rd gv]
  refine tsum_congr fun p => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun h => ?_
  rw [hJ, undo_swE, sndS_swE]
  have hfst : (fstS (swE rd gv (h, p))).restrict (Finset.subset_univ S) = o ↔
      h.restrict (Finset.subset_univ S) = undoOn rd gv o p := by
    constructor
    · intro e
      funext u
      have := congrFun e u
      show h ⟨u.1, _⟩ = o u - _
      rw [← this]
      show h ⟨u.1, _⟩ = h ⟨u.1, _⟩ + _ - _
      simp
    · intro e
      funext u
      have := congrFun e u
      show h ⟨u.1, _⟩ + _ = o u
      rw [show h ⟨u.1, Finset.mem_univ _⟩ = undoOn rd gv o p u from this]
      unfold undoOn
      simp
  by_cases h1 : h.restrict (Finset.subset_univ S) = undoOn rd gv o p
  · by_cases h2 : p.restrict (Finset.subset_univ S) = o' ∧ R p
    · rw [if_pos ⟨hfst.mpr h1, h2.1, h2.2⟩, if_pos h2, if_pos h1]
      ring
    · rw [if_neg (fun h' => h2 ⟨h'.2.1, h'.2.2⟩), if_neg h2]
      ring
  · rw [if_neg (fun h' => h1 (hfst.mp h'.1)), if_neg h1]
    ring

omit [DecidableEq V] in
open Classical in
/-- The marginal of a law as a weighted indicator sum. -/
lemma marginal_eq_tsum {α : V → Type*} (J : PMF (Assignment (α := α) (Finset.univ : Finset V)))
    {S : Finset V} (o : Assignment (α := α) S) :
    J.map (Assignment.restrict (Finset.subset_univ S)) o =
      ∑' s, J s * (if s.restrict (Finset.subset_univ S) = o then 1 else 0) := by
  classical
  rw [PMF.map_apply]
  refine tsum_congr fun s => ?_
  by_cases h : s.restrict (Finset.subset_univ S) = o
  · rw [if_pos h.symm, if_pos h, mul_one]
  · rw [if_neg (fun e => h e.symm), if_neg h, mul_zero]

end laws

/-! ## Equal observed laws and positivity -/

section obs

variable {u0 w0 : V} (rd : γ u0 → ZMod 2) (gv : ∀ v, β v)

omit [DecidableEq V] in
open Classical in
/-- **A marginal of a factorized law**, as a sum over the channel: if the law `J` of full
assignments of the switched model is `JA` at the hedge part with the switch undone times
`JB` at the channel part, its marginal on `S` is a sum over the channel `p` of `JB p` times
the marginal of `JA` at the hedge part with the switch of `p` undone. -/
theorem marg_of_joint {S : Finset V}
    (J : PMF (Assignment (α := fun v => β v × γ v) (Finset.univ : Finset V)))
    (JA : PMF (Assignment (α := β) (Finset.univ : Finset V)))
    (JB : PMF (Assignment (α := γ) (Finset.univ : Finset V)))
    (hJ : ∀ s, J s = JA (undo rd gv s) * JB (sndS s))
    (o : Assignment (α := fun v => β v × γ v) S) :
    J.map (Assignment.restrict (Finset.subset_univ S)) o =
      ∑' p, JB p *
        (if p.restrict (Finset.subset_univ S) = (fun u => (o u).2) then 1 else 0) *
        JA.map (Assignment.restrict (Finset.subset_univ S)) (undoOn rd gv (fun u => (o u).1) p) := by
  rw [marginal_eq_tsum]
  have hev := event_Msw rd gv J JA JB hJ (fun u => (o u).1) (fun u => (o u).2) (fun _ => True)
  simp only [and_true] at hev
  have hc : ∀ s : Assignment (α := fun v => β v × γ v) (Finset.univ : Finset V),
      (s.restrict (Finset.subset_univ S) = o) ↔
        ((fstS s).restrict (Finset.subset_univ S) = (fun u => (o u).1) ∧
          (sndS s).restrict (Finset.subset_univ S) = (fun u => (o u).2)) := by
    intro s
    constructor
    · intro h
      exact ⟨funext fun u => congrArg Prod.fst (congrFun h u),
        funext fun u => congrArg Prod.snd (congrFun h u)⟩
    · rintro ⟨h1, h2⟩
      funext u
      exact Prod.ext (congrFun h1 u) (congrFun h2 u)
  rw [show (∑' s, J s * (if s.restrict (Finset.subset_univ S) = o then 1 else 0)) =
      ∑' s, J s *
        (if (fstS s).restrict (Finset.subset_univ S) = (fun u => (o u).1) ∧
          (sndS s).restrict (Finset.subset_univ S) = (fun u => (o u).2) then 1 else 0) from
    tsum_congr fun s => by rw [if_congr (hc s) rfl rfl], hev]
  refine tsum_congr fun p => ?_
  rw [marginal_eq_tsum]

/-- **Equal observed laws.** Two models `A₁`, `A₂` with the same marginal on `S`, switched
with the same channel, have the same marginal on `S`, when the joint weights factorize. -/
theorem marg_Msw_eq {S : Finset V} (A₁ A₂ : G.CausalModel β) (B : G.CausalModel γ)
    (hJ₁ : ∀ s, (Msw A₁ B u0 rd gv).fullJoint s = A₁.fullJoint (undo rd gv s) * B.fullJoint (sndS s))
    (hJ₂ : ∀ s, (Msw A₂ B u0 rd gv).fullJoint s = A₂.fullJoint (undo rd gv s) * B.fullJoint (sndS s))
    (hm : A₁.marginal S = A₂.marginal S) :
    (Msw A₁ B u0 rd gv).marginal S = (Msw A₂ B u0 rd gv).marginal S := by
  ext o
  unfold CausalModel.marginal at hm ⊢
  rw [marg_of_joint rd gv _ _ _ hJ₁, marg_of_joint rd gv _ _ _ hJ₂, hm]

/-- **Positivity.** If `A` has a positive marginal on `S` and the channel gives every full
assignment positive weight, the switched model has a positive marginal on `S`, when its
joint weight factorizes. -/
theorem marg_Msw_ne_zero {S : Finset V} (A : G.CausalModel β) (B : G.CausalModel γ)
    [∀ v, Inhabited (γ v)]
    (hJ : ∀ s, (Msw A B u0 rd gv).fullJoint s = A.fullJoint (undo rd gv s) * B.fullJoint (sndS s))
    (hpos : ∀ a, A.marginal S a ≠ 0) (hB : ∀ p, B.fullJoint p ≠ 0)
    (o : Assignment (α := fun v => β v × γ v) S) :
    (Msw A B u0 rd gv).marginal S o ≠ 0 := by
  classical
  unfold CausalModel.marginal at hpos ⊢
  rw [marg_of_joint rd gv _ _ _ hJ]
  let p0 : Assignment (α := γ) (Finset.univ : Finset V) :=
    fun u => if h : u.1 ∈ S then (o ⟨u.1, h⟩).2 else default
  have hp0 : p0.restrict (Finset.subset_univ S) = (fun u => (o u).2) := by
    funext u
    show (if h : u.1 ∈ S then (o ⟨u.1, h⟩).2 else default) = (o u).2
    rw [dif_pos u.2]
  intro h0
  have := ENNReal.tsum_eq_zero.mp h0 p0
  rw [if_pos hp0, mul_one] at this
  exact mul_ne_zero (hB p0) (hpos _) this

end obs

end Idc
