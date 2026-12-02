/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Hedge.Complete

/-!
# Lemma U: the read values of the hedge models are fair coins under `do(x)`

Case 2 of the completeness of IDC (`docs/design-idc.md`, "Part B, step 3", step 2) uses
the product models `MP … false` and `MP … true` of `Hedge` for a hedge `F ⊊ F'`. A kernel
of these models reads the value of an observed node `w` only when `w` is a non-root of
`F'`: its `nxt` child reads it. Lemma U says that under every `do(x)` the values `a_w` of
any set `R` of observed non-roots of `F'` outside `X` are independent fair bits, in both
models. So the read coordinates of `W` have the same law in the two models, which is what
Brook's lemma (`Idc/Brook`) needs.

**How the proof goes.**

1. *A general shift* (`gsh`, `gsh2`). Add `t c` to the tree bit of every tree edge
   `(c, par c)` of `F'`, `Φ v` to the value of every observed node, and to the tail bit `b`
   the parity `betaΦ Φ` of the shifted roots whose tail passes the node. This is an
   involution (`gsh2_invol`). It changes the bit of an observed node `v` of `F'` by the
   tree incidence `incT two t v` of `t` plus the shifts of its `nxt` children, as the
   model `two` counts them (`sbV_gsh`).
2. *It keeps the joint law under `do(x)`* (`joint_gsh_do`, `joint2_gsh_do`) when `Φ` is `0`
   on `X` and equals the change of the bit at every observed node of `F'` outside `X`
   (`hrec`). The tail bits keep their noise terms by the recursion of `betaΦ` along the
   tails (`betaΦ_rec`, as `betaC_rec` in `Hedge/Product`).
3. *The tree bits can be solved for* (`exists_incT`). For every target `ψ` there is a `t`
   with `incT two t v = ψ v` at every observed non-root `v` of `F'`: the noisy root `r0`
   takes up the parity, and `inc_surj` solves the incidence on the tree of `F'` (for
   `two = false`), or separately on the tree of `F` and on the part outside `F` (for
   `two = true`, where a node of `F` does not count its children outside `F`).
4. *Lemma U* (`read_uniform`, `read_law_eq`). For any two values `c`, `c'` of the read
   coordinates `R`, take `Φ = c + c'` on `R`, `0` on the other non-roots, and on the roots
   the change of the bit. Step 3 gives `t`, step 2 says the shift keeps the joint law, and
   it maps the event `{a_R = c}` onto `{a_R = c'}`. So the law of `a_R` is constant, in
   both models, and two constant laws on a finite set are equal.

**Main results.** `PM.gsh`, `PM.gsh2`, `PM.joint_gsh_do`, `PM.joint2_gsh_do`,
`PM.exists_incT`, `PM.readS`, `PM.read_uniform`, `PM.read_law_eq`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Identification Identification.CFactor
open IdAlgo

namespace Hedge
namespace PM

variable {V : Type*} [DecidableEq V] [Fintype V]

/-! ## The general shift on the parity models -/

section gsh

variable (G : DAG V) (U F F' : Finset V) (D : Data V)

/-- The tree incidence of `t` at `v`, as the model `two` counts it: the edge above `v`
and the edges down to the children in scope. -/
noncomputable def incT (two : Bool) (t : V → ZMod 2) (v : V) : ZMod 2 :=
  (if v = D.ρ then 0 else t v) + ∑ c ∈ (CH U F' D v).filter (fun c => c ∈ scope F two v), t c

/-- **The general shift**: `t c` on the tree bit of every tree edge `(c, par c)` of `F'`,
`Φ v` on the value of every observed node. -/
noncomputable def gsh (t Φ : V → ZMod 2) (s : Assignment (α := Val U) (Finset.univ : Finset V)) :
    Assignment (α := Val U) (Finset.univ : Finset V) :=
  flipO U Φ (sh U F' D t s)

/-- The general shift is an involution. -/
lemma gsh_invol (t Φ : V → ZMod 2) (s : Assignment (α := Val U) (Finset.univ : Finset V)) :
    gsh U F' D t Φ (gsh U F' D t Φ s) = s := by
  funext u i
  simp only [gsh, flipO, sh]
  exact ZMod2.add_add_add_add_cancel _ _ _

/-- The shift adds `t c` to the bit of every tree edge of `F'`. -/
lemma lb_gsh (hD : Good G U F F' D) (t Φ : V → ZMod 2)
    (s : Assignment (α := Val U) (Finset.univ : Finset V)) {c : V} (hc : c ∈ F') (hcU : c ∉ U)
    (hcρ : c ≠ D.ρ) : lb U D (gsh U F' D t Φ s) c = lb U D s c + t c := by
  have hl := (hD.lat c hc hcU hcρ).1
  unfold gsh
  rw [lb_flipO U D _ _ hl, lb_shE U D F' t s hl,
    if_pos (show c ∈ EF U F' D from Finset.mem_filter.mpr ⟨hc, hcU, hcρ⟩)]

/-- The shift adds `Φ w` to the value of every observed `w`. -/
lemma ov_gsh (hD : Good G U F F' D) (t Φ : V → ZMod 2)
    (s : Assignment (α := Val U) (Finset.univ : Finset V)) {w : V} (hw : w ∉ U) :
    ov U (gsh U F' D t Φ s) w = ov U s w + Φ w := by
  unfold gsh
  rw [ov_flipO U _ _ hw]
  unfold ov
  rw [obs_shE U D F' (EF_lat G U F F' D hD) _ s hw]

/-- At an observed node where `Φ` is `0`, the shift changes nothing. -/
lemma gsh_obs_zero (hD : Good G U F F' D) (t Φ : V → ZMod 2)
    (s : Assignment (α := Val U) (Finset.univ : Finset V)) {w : V} (hw : w ∉ U) (h0 : Φ w = 0) :
    gsh U F' D t Φ s ⟨w, Finset.mem_univ w⟩ = s ⟨w, Finset.mem_univ w⟩ := by
  unfold gsh
  rw [flipO_obs U _ _ hw, obs_shE U D F' (EF_lat G U F F' D hD) _ s hw, h0]
  funext i
  exact add_zero _

/-- **The bit under the shift**: it grows by the tree incidence of `t` and the shifts of
the `nxt` children in scope. -/
theorem sbV_gsh (hD : Good G U F F' D) (two : Bool) (t Φ : V → ZMod 2)
    (s : Assignment (α := Val U) (Finset.univ : Finset V)) {v : V} (hvF' : v ∈ F') (hvU : v ∉ U) :
    sbV G U F F' D two (gsh U F' D t Φ s) v = sbV G U F F' D two s v +
      (incT U F F' D two t v +
        ∑ w ∈ (NX G U F F' v).filter (fun w => w ∈ scope F two v), Φ w) := by
  have hown : (if v = D.ρ then 0 else lb U D (gsh U F' D t Φ s) v) =
      (if v = D.ρ then 0 else lb U D s v) + (if v = D.ρ then 0 else t v) := by
    by_cases hρ : v = D.ρ
    · rw [if_pos hρ, if_pos hρ, if_pos hρ, add_zero]
    · rw [if_neg hρ, if_neg hρ, if_neg hρ, lb_gsh G U F F' D hD t Φ s hvF' hvU hρ]
  have hch : ∑ c ∈ (CH U F' D v).filter (fun c => c ∈ scope F two v),
      lb U D (gsh U F' D t Φ s) c =
      ∑ c ∈ (CH U F' D v).filter (fun c => c ∈ scope F two v), lb U D s c +
        ∑ c ∈ (CH U F' D v).filter (fun c => c ∈ scope F two v), t c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨hcF, hcU, hcρ, -⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hc).1
    exact lb_gsh G U F F' D hD t Φ s hcF hcU hcρ
  have hnx : ∑ w ∈ (NX G U F F' v).filter (fun w => w ∈ scope F two v),
      ov U (gsh U F' D t Φ s) w =
      ∑ w ∈ (NX G U F F' v).filter (fun w => w ∈ scope F two v), ov U s w +
        ∑ w ∈ (NX G U F F' v).filter (fun w => w ∈ scope F two v), Φ w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨-, hwU, -, -⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hw).1
    exact ov_gsh G U F F' D hD t Φ s hwU
  unfold sbV incT
  rw [hown, hch, hnx]
  ring

/-- **The shift keeps every factor of `do(x)`**, in both parity models, when `Φ` is `0` on
`X` and equals the change of the bit at every observed node of `F'` outside `X`. -/
theorem kfac_gsh_do {X0 Y0 : Finset V} (hH : IsHedge G U X0 Y0 F F') (hD : Good G U F F' D)
    (two : Bool) (X : Finset V) (hXU : ∀ v ∈ X, v ∉ U) (t Φ : V → ZMod 2)
    (hΦX : ∀ v ∈ X, Φ v = 0)
    (hrec : ∀ v ∈ F', v ∉ U → v ∉ X → Φ v = incT U F F' D two t v +
      ∑ w ∈ (NX G U F F' v).filter (fun w => w ∈ scope F two v), Φ w)
    (x : Assignment (α := Val U) X) (s : Assignment (α := Val U) (Finset.univ : Finset V))
    (v : V) :
    kfac (doModel (M G U F F' D two) X x) Finset.univ (gsh U F' D t Φ s) v =
      kfac (doModel (M G U F F' D two) X x) Finset.univ s v := by
  rw [kfac_doModel, kfac_doModel]
  by_cases hv : v ∈ X
  · rw [dif_pos hv, dif_pos hv, gsh_obs_zero G U F F' D hD t Φ s (hXU v hv) (hΦX v hv)]
  · rw [dif_neg hv, dif_neg hv]
    by_cases hvU : v ∈ U
    · rw [kfac_lat G U F F' D two _ hvU, kfac_lat G U F F' D two _ hvU]
    by_cases hvF' : v ∈ F'
    swap
    · rw [kfac_out G U F F' D two _ hvU hvF', kfac_out G U F F' D two _ hvU hvF']
    have hrd : rd (gsh U F' D t Φ s ⟨v, Finset.mem_univ v⟩) 0 =
        rd (s ⟨v, Finset.mem_univ v⟩) 0 + Φ v :=
      ov_gsh G U F F' D hD t Φ s hvU
    have hsb : sb G U F F' D two v (rdS G U (gsh U F' D t Φ s) v) =
        sb G U F F' D two v (rdS G U s v) + Φ v := by
      rw [sb_read G U F F' D two hH hD _ hvF' hvU, sb_read G U F F' D two hH hD _ hvF' hvU,
        sbV_gsh G U F F' D hD two t Φ s hvF' hvU, ← hrec v hvF' hvU hv]
    by_cases hr : v = D.r0
    · rw [kfac_r0 G U F F' D two _ hvU hvF' hr, kfac_r0 G U F F' D two _ hvU hvF' hr, hrd, hsb,
        ZMod2.add_add_add_cancel]
    · rw [kfac_obs G U F F' D two _ hvU hvF' hr, kfac_obs G U F F' D two _ hvU hvF' hr, hrd,
        hsb]
      simp only [add_left_inj]

/-- **The shift keeps the joint law under `do(x)`**, in both parity models. -/
theorem joint_gsh_do {X0 Y0 : Finset V} (hH : IsHedge G U X0 Y0 F F') (hD : Good G U F F' D)
    (two : Bool) (X : Finset V) (hXU : ∀ v ∈ X, v ∉ U) (t Φ : V → ZMod 2)
    (hΦX : ∀ v ∈ X, Φ v = 0)
    (hrec : ∀ v ∈ F', v ∉ U → v ∉ X → Φ v = incT U F F' D two t v +
      ∑ w ∈ (NX G U F F' v).filter (fun w => w ∈ scope F two v), Φ w)
    (x : Assignment (α := Val U) X) (s : Assignment (α := Val U) (Finset.univ : Finset V)) :
    (doModel (M G U F F' D two) X x).fullJoint (gsh U F' D t Φ s) =
      (doModel (M G U F F' D two) X x).fullJoint s := by
  rw [fullJoint_apply_prod, fullJoint_apply_prod]
  exact Finset.prod_congr rfl
    (fun v _ => kfac_gsh_do G U F F' D hH hD two X hXU t Φ hΦX hrec x s v)

end gsh

/-! ## The general shift on the product models -/

section gsh2

variable (G : DAG V) (U F F' : Finset V) (D : Data V) (X Y : Finset V)

/-- Where the tail bits must change when the observed roots are shifted by `Φ`: the
parity of the shifted roots whose tail passes `w`. -/
noncomputable def betaΦ (Φ : V → ZMod 2) (w : V) : ZMod 2 :=
  ∑ r ∈ RO G U F, Φ r * tI G X Y r w

/-- **The general shift on the product models**: `gsh` on the first coordinate, `betaΦ`
added to the tail bit. -/
noncomputable def gsh2 (t Φ : V → ZMod 2)
    (s : Assignment (α := Val2 U) (Finset.univ : Finset V)) :
    Assignment (α := Val2 U) (Finset.univ : Finset V) :=
  fun u => (gsh U F' D t Φ (fstA U s) u, (s u).2 + betaΦ G U F X Y Φ u.1)

/-- The first coordinate of `gsh2` is `gsh` of the first coordinate. -/
lemma fstA_gsh2 (t Φ : V → ZMod 2) (s : Assignment (α := Val2 U) (Finset.univ : Finset V)) :
    fstA U (gsh2 G U F F' D X Y t Φ s) = gsh U F' D t Φ (fstA U s) := rfl

/-- `gsh2` is an involution. -/
lemma gsh2_invol (t Φ : V → ZMod 2) (s : Assignment (α := Val2 U) (Finset.univ : Finset V)) :
    gsh2 G U F F' D X Y t Φ (gsh2 G U F F' D X Y t Φ s) = s := by
  funext u
  show (gsh U F' D t Φ (fstA U (gsh2 G U F F' D X Y t Φ s)) u,
    (s u).2 + betaΦ G U F X Y Φ u.1 + betaΦ G U F X Y Φ u.1) = s u
  rw [fstA_gsh2, gsh_invol, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rfl

/-- The recursion for `betaΦ` along the tails (from `tI_rec`). -/
lemma betaΦ_rec (hH : IsHedge G U X Y F F') (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (Φ : V → ZMod 2) (v : V) :
    betaΦ G U F X Y Φ v = (if v ∈ RO G U F then Φ v else 0) +
      ∑ w ∈ TC G U X Y v, betaΦ G U F X Y Φ w := by
  unfold betaΦ TC
  have hrw : ∀ r ∈ RO G U F, Φ r * tI G X Y r v =
      (if v = r then Φ r else 0) +
        ∑ w ∈ (AY G X Y).filter (fun w => w ∉ U ∧ w ∉ Y ∧ tp G X Y w = v),
          Φ r * tI G X Y r w := by
    intro r hr
    have hrA : r ∈ AY G X Y := hH.anc (Finset.mem_filter.mp hr).1
    rw [tI_rec G X Y hroot hrA (Finset.mem_filter.mp hr).2, mul_add, Finset.mul_sum]
    congr 1
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hrw, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_comm]

/-- `betaΦ` vanishes on `X`: the tails from the roots avoid `X`. -/
lemma betaΦ_X (hH : IsHedge G U X Y F F') (Φ : V → ZMod 2) {v : V} (hv : v ∈ X) :
    betaΦ G U F X Y Φ v = 0 := by
  unfold betaΦ
  apply Finset.sum_eq_zero
  intro r hr
  have hrF := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  have hrA : r ∈ AY G X Y := hH.anc (Finset.mem_filter.mp hr).1
  have h0 : tI G X Y r v = 0 := by
    unfold tI
    rw [if_neg]
    rintro ⟨k, hk⟩
    apply tp_iter_notX G X Y hrA (hH.out r hrF) k
    rw [hk]
    exact hv
  rw [h0, mul_zero]

/-- **`gsh2` keeps every noise term of the tail bits.** -/
theorem etaS_gsh2 (hH : IsHedge G U X Y F F') (hD : Good G U F F' D)
    (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (t Φ : V → ZMod 2)
    (s : Assignment (α := Val2 U) (Finset.univ : Finset V)) (v : V) :
    etaS G U F X Y (gsh2 G U F F' D X Y t Φ s) v = etaS G U F X Y s v := by
  have hb : ∀ w, (gsh2 G U F F' D X Y t Φ s ⟨w, Finset.mem_univ w⟩).2 =
      (s ⟨w, Finset.mem_univ w⟩).2 + betaΦ G U F X Y Φ w := fun w => rfl
  rw [etaS_eq, etaS_eq]
  simp only [hb, Finset.sum_add_distrib]
  rw [betaΦ_rec G U F F' X Y hH hroot Φ v]
  by_cases hvRO : v ∈ RO G U F
  · have ha : rd (gsh2 G U F F' D X Y t Φ s ⟨v, Finset.mem_univ v⟩).1 0 =
        rd (s ⟨v, Finset.mem_univ v⟩).1 0 + Φ v :=
      ov_gsh G U F F' D hD t Φ (fstA U s) (Finset.mem_filter.mp hvRO).2
    simp only [if_pos hvRO]
    rw [ha]
    exact ZMod2.add_add_add_cancel_pairs _ _ _ _ _
  · simp only [if_neg hvRO]
    exact ZMod2.add_add_add_cancel_pairs_zero _ _ _

/-- **`gsh2` keeps every factor of `do(x)`**, in both product models. -/
theorem kfac2_gsh_do (hH : IsHedge G U X Y F F') (hD : Good G U F F' D)
    (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hXU : ∀ v ∈ X, v ∉ U) (two : Bool)
    (t Φ : V → ZMod 2) (hΦX : ∀ v ∈ X, Φ v = 0)
    (hrec : ∀ v ∈ F', v ∉ U → v ∉ X → Φ v = incT U F F' D two t v +
      ∑ w ∈ (NX G U F F' v).filter (fun w => w ∈ scope F two v), Φ w)
    (x : Assignment (α := Val2 U) X) (s : Assignment (α := Val2 U) (Finset.univ : Finset V))
    (v : V) :
    kfac (doModel (MP G U F F' D X Y two) X x) Finset.univ (gsh2 G U F F' D X Y t Φ s) v =
      kfac (doModel (MP G U F F' D X Y two) X x) Finset.univ s v := by
  rw [kfac_doModel, kfac_doModel]
  by_cases hv : v ∈ X
  · rw [dif_pos hv, dif_pos hv]
    have hpv : gsh2 G U F F' D X Y t Φ s ⟨v, Finset.mem_univ v⟩ = s ⟨v, Finset.mem_univ v⟩ := by
      show (gsh U F' D t Φ (fstA U s) ⟨v, Finset.mem_univ v⟩,
        (s ⟨v, Finset.mem_univ v⟩).2 + betaΦ G U F X Y Φ v) = s ⟨v, Finset.mem_univ v⟩
      rw [gsh_obs_zero G U F F' D hD t Φ _ (hXU v hv) (hΦX v hv),
        betaΦ_X G U F F' X Y hH Φ hv, add_zero]
      rfl
    rw [hpv]
  · rw [dif_neg hv, dif_neg hv, kfac2_eq, kfac2_eq, etaS_gsh2 G U F F' D X Y hH hD hroot]
    congr 1
    have h := kfac_gsh_do G U F F' D hH hD two X hXU t Φ hΦX hrec (fun w => (x w).1) (fstA U s) v
    rw [kfac_doModel, kfac_doModel, dif_neg hv, dif_neg hv] at h
    exact h

/-- **`gsh2` keeps the joint law under `do(x)`**, in both product models. -/
theorem joint2_gsh_do (hH : IsHedge G U X Y F F') (hD : Good G U F F' D)
    (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hXU : ∀ v ∈ X, v ∉ U) (two : Bool)
    (t Φ : V → ZMod 2) (hΦX : ∀ v ∈ X, Φ v = 0)
    (hrec : ∀ v ∈ F', v ∉ U → v ∉ X → Φ v = incT U F F' D two t v +
      ∑ w ∈ (NX G U F F' v).filter (fun w => w ∈ scope F two v), Φ w)
    (x : Assignment (α := Val2 U) X) (s : Assignment (α := Val2 U) (Finset.univ : Finset V)) :
    (doModel (MP G U F F' D X Y two) X x).fullJoint (gsh2 G U F F' D X Y t Φ s) =
      (doModel (MP G U F F' D X Y two) X x).fullJoint s := by
  rw [fullJoint_apply_prod, fullJoint_apply_prod]
  exact Finset.prod_congr rfl
    (fun v _ => kfac2_gsh_do G U F F' D X Y hH hD hroot hXU two t Φ hΦX hrec x s v)

end gsh2

/-! ## Solving for the tree bits -/

section solve

variable (G : DAG V) (U F F' : Finset V) (D : Data V)

/-- In `M1`, `incT` is the incidence on the tree of `F'`. -/
lemma incT_false (t : V → ZMod 2) (v : V) :
    incT U F F' D false t v = inc (OF U F') D.ρ D.par t v := by
  unfold incT inc
  rw [scope_false, filter_univ]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext c
  simp only [CH, OF, Finset.mem_filter]
  tauto

/-- In `M2`, at a node of `F`, `incT` is the incidence on the tree of `F`. -/
lemma incT_true_in (hFF' : F ⊆ F') (t : V → ZMod 2) {v : V} (hv : v ∈ F) :
    incT U F F' D true t v = inc (OF U F) D.ρ D.par t v := by
  rw [← incF_eq_inc U F F' D hFF']
  unfold incT incF
  rw [scope_true_in F hv]

/-- In `M2`, at a node outside `F`, `incT` is the incidence on the tree of `F'`. -/
lemma incT_true_out (t : V → ZMod 2) {v : V} (hv : v ∉ F) :
    incT U F F' D true t v = inc (OF U F') D.ρ D.par t v := by
  unfold incT inc
  rw [scope_true_out F hv, filter_univ]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext c
  simp only [CH, OF, Finset.mem_filter]
  tauto

/-- The target with the parity moved to `r0`: `ψ` at the non-roots, at `r0` the sum of
`ψ` over the non-roots of `S`, `0` at the other roots. -/
noncomputable def tgt (S : Finset V) (ψ : V → ZMod 2) (v : V) : ZMod 2 :=
  if v ∈ rootsIn G F then (if v = D.r0 then ∑ u ∈ S.filter (fun u => u ∉ rootsIn G F), ψ u else 0)
  else ψ v

/-- The target sums to zero over `S` when `S` contains `r0`. -/
lemma sum_tgt (hD : Good G U F F' D) (S : Finset V) (hr0 : D.r0 ∈ S) (ψ : V → ZMod 2) :
    ∑ v ∈ S, tgt G F D S ψ v = 0 := by
  unfold tgt
  rw [← Finset.sum_filter_add_sum_filter_not S (fun v => v ∈ rootsIn G F)]
  have h1 : ∑ v ∈ S.filter (fun v => v ∈ rootsIn G F),
      (if v ∈ rootsIn G F then (if v = D.r0 then
        ∑ u ∈ S.filter (fun u => u ∉ rootsIn G F), ψ u else 0) else ψ v) =
      ∑ u ∈ S.filter (fun u => u ∉ rootsIn G F), ψ u := by
    rw [Finset.sum_congr rfl (fun v hv => if_pos (Finset.mem_filter.mp hv).2),
      Finset.sum_ite_eq', if_pos (Finset.mem_filter.mpr ⟨hr0, hD.r0R⟩)]
  have h2 : ∑ v ∈ S.filter (fun v => v ∉ rootsIn G F),
      (if v ∈ rootsIn G F then (if v = D.r0 then
        ∑ u ∈ S.filter (fun u => u ∉ rootsIn G F), ψ u else 0) else ψ v) =
      ∑ u ∈ S.filter (fun u => u ∉ rootsIn G F), ψ u :=
    Finset.sum_congr rfl (fun v hv => if_neg (Finset.mem_filter.mp hv).2)
  rw [h1, h2, CharTwo.add_self_eq_zero]

/-- **The tree bits can be solved for**: for every target `ψ` there is a `t` whose tree
incidence, as the model `two` counts it, is `ψ` at every observed non-root of `F'`. -/
theorem exists_incT (hD : Good G U F F' D) (hFF' : F ⊆ F') {d d' : V → ℕ}
    (T : ParTree (OF U F) D.ρ D.par d) (T' : ParTree (OF U F') D.ρ D.par d') (two : Bool)
    (ψ : V → ZMod 2) :
    ∃ t : V → ZMod 2, ∀ v ∈ F', v ∉ U → v ∉ rootsIn G F → incT U F F' D two t v = ψ v := by
  have hr0F : D.r0 ∈ F := (Finset.mem_filter.mp hD.r0R).1
  have hr0 : D.r0 ∈ OF U F := Finset.mem_filter.mpr ⟨hr0F, hD.r0U⟩
  have hr0' : D.r0 ∈ OF U F' := Finset.mem_filter.mpr ⟨hFF' hr0F, hD.r0U⟩
  obtain ⟨b2, hb2⟩ := inc_surj (OF U F').card (OF U F') (tgt G F D (OF U F') ψ) rfl T'
    (sum_tgt G U F F' D hD _ hr0' ψ)
  cases two with
  | false =>
    refine ⟨b2, fun v hv hvU hvR => ?_⟩
    rw [incT_false, hb2 v (Finset.mem_filter.mpr ⟨hv, hvU⟩)]
    unfold tgt
    rw [if_neg hvR]
  | true =>
    obtain ⟨b1, hb1⟩ := inc_surj (OF U F).card (OF U F) (tgt G F D (OF U F) ψ) rfl T
      (sum_tgt G U F F' D hD _ hr0 ψ)
    refine ⟨fun c => if c ∈ F then b1 c else b2 c, fun v hv hvU hvR => ?_⟩
    by_cases hvF : v ∈ F
    · rw [incT_true_in U F F' D hFF' _ hvF]
      have he : inc (OF U F) D.ρ D.par (fun c => if c ∈ F then b1 c else b2 c) v =
          inc (OF U F) D.ρ D.par b1 v := by
        have hv1 : (fun c => if c ∈ F then b1 c else b2 c) v = b1 v := if_pos hvF
        unfold inc
        rw [hv1]
        congr 1
        exact Finset.sum_congr rfl fun u hu =>
          if_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
      rw [he, hb1 v (Finset.mem_filter.mpr ⟨hvF, hvU⟩)]
      unfold tgt
      rw [if_neg hvR]
    · rw [incT_true_out U F F' D _ hvF]
      have he : inc (OF U F') D.ρ D.par (fun c => if c ∈ F then b1 c else b2 c) v =
          inc (OF U F') D.ρ D.par b2 v := by
        have hv1 : (fun c => if c ∈ F then b1 c else b2 c) v = b2 v := if_neg hvF
        unfold inc
        rw [hv1]
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        have h := Finset.mem_filter.mp hu
        have huU : u ∉ U := (Finset.mem_filter.mp h.1).2
        have huρ : u ≠ D.ρ := h.2.1
        have hpu : D.par u = v := h.2.2
        have huF : u ∉ F := fun huF => hvF (hpu ▸ hD.parF u huF huU huρ)
        exact if_neg huF
      rw [he, hb2 v (Finset.mem_filter.mpr ⟨hv, hvU⟩)]
      unfold tgt
      rw [if_neg hvR]

end solve

/-! ## Lemma U -/

section lemmaU

variable (G : DAG V) (U F F' : Finset V) (D : Data V) (X Y : Finset V)

/-- The read values on `R`: the bit `a_w` of every `w ∈ R`. -/
def readS (R : Finset V) (s : Assignment (α := Val2 U) (Finset.univ : Finset V)) :
    {w // w ∈ R} → ZMod 2 :=
  fun w => rd (s ⟨w.1, Finset.mem_univ _⟩).1 0

/-- **Lemma U, the law is constant.** Under `do(x)`, in both product models, the values
`a_R` of a set `R` of observed non-roots of `F'` outside `X` take every value with the
same probability. -/
theorem read_uniform (hH : IsHedge G U X Y F F') (hD : Good G U F F' D)
    (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hXU : ∀ v ∈ X, v ∉ U) {d d' : V → ℕ}
    (T : ParTree (OF U F) D.ρ D.par d) (T' : ParTree (OF U F') D.ρ D.par d') (two : Bool)
    (R : Finset V) (hR : ∀ w ∈ R, w ∈ F' ∧ w ∉ U ∧ w ∉ rootsIn G F ∧ w ∉ X)
    (x : Assignment (α := Val2 U) X) (c c' : {w // w ∈ R} → ZMod 2) :
    (doModel (MP G U F F' D X Y two) X x).fullJoint.map (readS U R) c =
      (doModel (MP G U F F' D X Y two) X x).fullJoint.map (readS U R) c' := by
  -- the shift: `c + c'` on `R`, `0` on the other non-roots, the change of the bit on roots
  let Φ0 : V → ZMod 2 := fun v => if h : v ∈ R then c ⟨v, h⟩ + c' ⟨v, h⟩ else 0
  let nx : V → ZMod 2 := fun v =>
    ∑ w ∈ (NX G U F F' v).filter (fun w => w ∈ scope F two v), Φ0 w
  obtain ⟨t, ht⟩ := exists_incT G U F F' D hD hH.sub T T' two (fun v => Φ0 v + nx v)
  let Φ : V → ZMod 2 := fun v => if v ∈ rootsIn G F then incT U F F' D two t v + nx v else Φ0 v
  have hΦ0X : ∀ v ∈ X, Φ0 v = 0 := fun v hv => dif_neg (fun h => (hR v h).2.2.2 hv)
  have hrootX : ∀ v ∈ X, v ∉ rootsIn G F := fun v hv hvR =>
    hH.out v (Finset.mem_filter.mp hvR).1 hv
  have hΦX : ∀ v ∈ X, Φ v = 0 := fun v hv => by
    show (if v ∈ rootsIn G F then _ else Φ0 v) = 0
    rw [if_neg (hrootX v hv), hΦ0X v hv]
  have hnx : ∀ v, ∑ w ∈ (NX G U F F' v).filter (fun w => w ∈ scope F two v), Φ w = nx v :=
    fun v => Finset.sum_congr rfl fun w hw =>
      if_neg (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.2.1
  have hrec : ∀ v ∈ F', v ∉ U → v ∉ X → Φ v = incT U F F' D two t v +
      ∑ w ∈ (NX G U F F' v).filter (fun w => w ∈ scope F two v), Φ w := by
    intro v hv hvU _
    rw [hnx v]
    show (if v ∈ rootsIn G F then _ else Φ0 v) = _
    by_cases hvR : v ∈ rootsIn G F
    · rw [if_pos hvR]
    · rw [if_neg hvR, ht v hv hvU hvR, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  let g := gsh2 G U F F' D X Y t Φ
  have hinv : ∀ s, g (g s) = s := gsh2_invol G U F F' D X Y t Φ
  have hJ : ∀ s, (doModel (MP G U F F' D X Y two) X x).fullJoint (g s) =
      (doModel (MP G U F F' D X Y two) X x).fullJoint s :=
    joint2_gsh_do G U F F' D X Y hH hD hroot hXU two t Φ hΦX hrec x
  have hread : ∀ s, readS U R (g s) = fun w => readS U R s w + (c w + c' w) := by
    intro s
    funext w
    obtain ⟨hwF', hwU, hwR, -⟩ := hR w.1 w.2
    have e : readS U R (g s) w = ov U (gsh U F' D t Φ (fstA U s)) w.1 := rfl
    rw [e, ov_gsh G U F F' D hD t Φ (fstA U s) hwU]
    show ov U (fstA U s) w.1 + (if w.1 ∈ rootsIn G F then _ else Φ0 w.1) = _
    rw [if_neg hwR]
    show _ + (if h : w.1 ∈ R then c ⟨w.1, h⟩ + c' ⟨w.1, h⟩ else 0) = _
    rw [dif_pos w.2]
    rfl
  have key : ∀ x y z : ZMod 2, (x = y + (x + z)) ↔ (z = y) := by decide
  rw [PMF.map_apply, PMF.map_apply]
  refine ((Function.Involutive.toPerm g hinv).tsum_eq _).symm.trans ?_
  apply tsum_congr
  intro s
  erw [Function.Involutive.coe_toPerm]
  simp only [hJ, hread, funext_iff, key]

omit [DecidableEq V] [Fintype V] in
/-- Two constant laws on a finite nonempty type are equal. -/
lemma pmf_eq_of_const {β : Type*} [Fintype β] [Nonempty β] (p q : PMF β)
    (hp : ∀ a b, p a = p b) (hq : ∀ a b, q a = q b) : p = q := by
  ext a
  have hs : ∀ r : PMF β, (∀ a b, r a = r b) → (Fintype.card β : ENNReal) * r a = 1 := by
    intro r hr
    rw [← r.tsum_coe, tsum_fintype, Finset.sum_congr rfl (fun b _ => hr b a), Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ]
  have hc0 : (Fintype.card β : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hct : (Fintype.card β : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have e := (hs p hp).trans (hs q hq).symm
  exact (ENNReal.mul_right_inj hc0 hct).mp e

/-- **Lemma U.** Under `do(x)`, the two product models give the read values `a_R` of a set
`R` of observed non-roots of `F'` outside `X` the same law (both uniform). -/
theorem read_law_eq (hH : IsHedge G U X Y F F') (hD : Good G U F F' D)
    (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hXU : ∀ v ∈ X, v ∉ U) {d d' : V → ℕ}
    (T : ParTree (OF U F) D.ρ D.par d) (T' : ParTree (OF U F') D.ρ D.par d')
    (R : Finset V) (hR : ∀ w ∈ R, w ∈ F' ∧ w ∉ U ∧ w ∉ rootsIn G F ∧ w ∉ X)
    (x : Assignment (α := Val2 U) X) :
    (doModel (MP G U F F' D X Y false) X x).fullJoint.map (readS U R) =
      (doModel (MP G U F F' D X Y true) X x).fullJoint.map (readS U R) :=
  pmf_eq_of_const _ _
    (read_uniform G U F F' D X Y hH hD hroot hXU T T' false R hR x)
    (read_uniform G U F F' D X Y hH hD hroot hXU T T' true R hR x)

end lemmaU

end PM
end Hedge
