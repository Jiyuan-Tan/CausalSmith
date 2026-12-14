/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Idc.PathChannel

/-!
# Lemma P: the path channel carries `δ` to `y₀`

Lemma P of `docs/design-idc.md` ("Part B, step 3", step 5): under every `do(x)`, on the
event that every coordinate of every node of `W` is `0`, the 2×2 matrix of the bit `δ` at
position `k − 1` of the back-door path (the parent of `W0`) and the bit at `y₀` has a
nonzero determinant (`lemmaP`). The path channel and its bits as sums of noise terms are
in `Idc/PathChannel`.

**How the proof goes.**

1. *The event on `W`* (`W_event`). A coordinate of a node of `W` is either the observation
   of a collider (`bit_obs`), or a fair coin that no bit reads (`inactW`). So the event is
   `oη t = 0` for every collider `t` and `η e = 0` for the free coordinates, which split
   off as a positive factor by independence.
2. *One trek at a time* (`BPath.Me`, `BPath.det_Me`). For a position `e` with a right edge,
   `Me e` is the matrix of the bit at `e` and the bit at `y₀`, given the observations of
   the colliders before `e`. If the run before the source of `e` reaches `y₀`, there is no
   collider before `e` and `Me e` is a trek matrix (`trek_sum`). Otherwise its left end
   `ℓ` is a collider; the coordinates before `ℓ` and those from `ℓ` on are independent,
   and `Me e` is the trek matrix from `ℓ` to `e` (with the noise of `ℓ` and its chain on
   the left side) times `Me (ℓ − 1)`. Trek matrices have nonzero determinants
   (`det2_trek`), and determinants multiply (`det2_mul`).
3. *Lemma P* (`lemmaP`). The channel's law under `do(x)` is the product weight of its
   noise terms (`joint_do_BN`), and the noise map is a bijection (`tsum_nmap`), so the
   matrix of Lemma P is a positive constant times `Me (k − 1)`. The laws are good
   (`BPath.GoodLaw`): positive at the positions, biased (`noise`) at every position with an
   input, since latent nodes are roots, and on the chains.

**Main results.** `Idc.W_event`, `Idc.BPath.det_Me`, `Idc.lemmaP`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus
open scoped ENNReal

namespace Idc

variable {V : Type*} [DecidableEq V] [Fintype V]

/-! ## One trek at a time -/

section induction

variable {G : DAG V} {X Y W : Finset V} {w0 : V} (P : BPath G X Y W w0)
  (q : V × PK V → PMF (ZMod 2))

/-- The sums over positions from `ℓ` on read only coordinates at positions from `ℓ` on. -/
lemma BPath.rd_πs_above {a b ℓ : ℕ} (ha : ℓ ≤ a) (hb : b < Fintype.card V) :
    RdOn (below V ℓ)ᶜ (P.πs a b) :=
  RdOn.sum _ _ fun u hu => Finset.mem_compl.mpr fun h => by
    have := mem_below.mp h
    rw [P.πc_pos (by have := (Finset.mem_Icc.mp hu).2; omega)] at this
    have := (Finset.mem_Icc.mp hu).1
    omega

/-- The chain sum of `t ≥ ℓ` reads only coordinates at positions from `ℓ` on. -/
lemma BPath.rd_chS_above {t ℓ : ℕ} (ht : ℓ ≤ t) (htk : t < Fintype.card V) :
    RdOn (below V ℓ)ᶜ (P.chS t) := by
  classical
  intro η η' h
  unfold BPath.chS
  split_ifs
  · rfl
  · exact Finset.sum_congr rfl fun j _ => h _ (Finset.mem_compl.mpr fun h' => by
      have := mem_below.mp h'
      rw [P.cc_pos htk] at this
      omega)

/-- **The matrix for a position `e` with a right edge**: the joint weight of the bit at
`e` and the bit at `y₀`, together with the observations of the colliders before `e`. -/
noncomputable def BPath.Me (e : ℕ) (c b : ZMod 2) : ℝ≥0∞ :=
  ∑ η, prodW q η * ((if P.πs (P.srcL e) e η = c then 1 else 0) *
    ((if P.πs 0 (P.fT 0) η = b then 1 else 0) *
      ∏ t ∈ P.coll e, (if P.oη t η = 0 then 1 else 0)))

/-- The entries of `Me` are finite. -/
lemma BPath.Me_ne_top (e : ℕ) (c b : ZMod 2) : P.Me q e c b ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top (sum_prodW_le q _ fun η => ?_)
  refine mul_le_one' (by split_ifs <;> simp) (mul_le_one' (by split_ifs <;> simp) ?_)
  exact Finset.prod_le_one' fun t _ => by split_ifs <;> simp

/-- Splitting `a + r = 0` by the common value. -/
lemma ind_zero_split (a r : ZMod 2) :
    (if a + r = 0 then (1 : ℝ≥0∞) else 0) =
      ∑ c' : ZMod 2, (if a = c' then 1 else 0) * (if r = c' then 1 else 0) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rw [ZMod2.univ_eq, Finset.sum_pair (by decide)]
  rcases ZMod2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases ZMod2.eq_zero_or_eq_one r with rfl | rfl <;>
    simp only [h01, h01.symm, h11, zero_add, add_zero, if_true, if_false, mul_one, mul_zero]

/-- The hypotheses on the laws: positive at the positions, biased where a position has an
input, and on the chains. -/
structure BPath.GoodLaw : Prop where
  pos : ∀ u < P.k, q (P.πc u) 0 ≠ 0 ∧ q (P.πc u) 1 ≠ 0
  noisy : ∀ u < P.k, (0 < u ∧ P.d (u - 1) = true) ∨ P.d u = false →
    q (P.πc u) 0 ≠ q (P.πc u) 1
  chain : ∀ t, P.hasCh t → ∀ j, 0 < j → j ≤ P.m t → q (P.cc t j) 0 ≠ q (P.cc t j) 1

/-- **Lemma P, the induction**: for every position `e` with a right edge, the matrix `Me`
has a nonzero determinant. -/
theorem BPath.det_Me (hq : P.GoodLaw q) :
    ∀ e, e < P.k → P.d e = true → det2 (P.Me q e) ≠ 0 := by
  classical
  have hkn := P.hkn
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro he hde
  have hs := P.srcL_le e
  by_cases hℓ : P.left e = 0
  · -- one trek: no collider before `e`
    have hcoll : P.coll e = ∅ := by
      unfold BPath.coll
      refine Finset.filter_eq_empty_iff.mpr fun t ht hC => ?_
      exact P.not_isC_between (t := t) (by rw [hℓ]; exact hC.1) (Finset.mem_range.mp ht) hC
    have hf0 : P.fT 0 = P.srcL e := by
      have := P.fT_left he hde
      rwa [hℓ] at this
    let s := P.srcL e
    let R := (Finset.Ioc s e).image P.πc
    let L := (Finset.Ico 0 s).image P.πc
    have hsR : P.πc s ∉ R := fun h => by
      obtain ⟨u, hu, hue⟩ := Finset.mem_image.mp h
      have := P.πc_inj (by have := (Finset.mem_Ioc.mp hu).2; omega) (by omega) hue
      have := (Finset.mem_Ioc.mp hu).1
      omega
    have hsL : P.πc s ∉ L := fun h => by
      obtain ⟨u, hu, hue⟩ := Finset.mem_image.mp h
      have := P.πc_inj (by have := (Finset.mem_Ico.mp hu).2; omega) (by omega) hue
      have := (Finset.mem_Ico.mp hu).2
      omega
    have hRL : Disjoint R L := Finset.disjoint_left.mpr fun x hxR hxL => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxR
      obtain ⟨u', hu', hue⟩ := Finset.mem_image.mp hxL
      have := P.πc_inj (by have := (Finset.mem_Ico.mp hu').2; omega)
        (by have := (Finset.mem_Ioc.mp hu).2; omega) hue
      have := (Finset.mem_Ico.mp hu').2
      have := (Finset.mem_Ioc.mp hu).1
      omega
    have hMe : P.Me q e = fun c b => q (P.πc s) 0 * (psum q R c * psum q L b) +
        q (P.πc s) 1 * (psum q R (c + 1) * psum q L (b + 1)) := by
      funext c b
      rw [← trek_sum q (P.πc s) R L hsR hsL hRL c b]
      unfold BPath.Me
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [hcoll, Finset.prod_empty, mul_one, hf0, P.πs_right (le_refl _ |>.trans hs)
        (by omega), P.πs_left (Nat.zero_le _) (by omega)]
    rw [hMe]
    refine det2_trek q (P.πc s) R L (hq.pos s (by omega)).1 (hq.pos s (by omega)).2 ?_ ?_
    · refine bias_psum q R fun x hx => ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hu
      refine hq.noisy u (by omega) (Or.inl ⟨by omega, ?_⟩)
      exact P.srcL_run e (u - 1) (by omega) (by omega)
    · refine bias_psum q L fun x hx => ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨-, h2⟩ := Finset.mem_Ico.mp hu
      refine hq.noisy u (by omega) (Or.inr ?_)
      exact P.left_run e u (by rw [hℓ]; exact Nat.zero_le _) h2
  · -- a collider at the left end `ℓ`
    have hℓ0 : 0 < P.left e := Nat.pos_of_ne_zero hℓ
    have hC := P.left_isC he hℓ0
    have hlt := P.left_lt e hℓ0
    let ℓ := P.left e
    let s := P.srcL e
    have hd1 : P.d (ℓ - 1) = true := P.left_min e hℓ0
    have hcoll : P.coll e = insert ℓ (P.coll (ℓ - 1)) := by
      ext t
      simp only [BPath.coll, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hte, htC⟩
        rcases Nat.lt_trichotomy t ℓ with h | h | h
        · right
          refine ⟨?_, htC⟩
          by_contra hge
          have : t = ℓ - 1 := by omega
          rw [this] at htC
          exact P.not_isC_of_d hd1 htC
        · left; exact h
        · exact absurd htC (P.not_isC_between h hte)
      · rintro (h | ⟨h1, h2⟩)
        · rw [h]; exact ⟨by omega, hC⟩
        · exact ⟨by omega, h2⟩
    have hnot : ℓ ∉ P.coll (ℓ - 1) := by
      simp only [BPath.coll, Finset.mem_filter, Finset.mem_range]
      omega
    have hfs : P.fT (ℓ + 1) = s := P.fT_left_succ he hde hℓ0
    have hf0 : P.fT 0 ≤ ℓ - 1 := P.fT_le (a := 0) (s := ℓ - 1) (by omega) (Nat.zero_le _) hd1
    -- the coordinates of the last trek
    let R := (Finset.Ioc s e).image P.πc
    let L := (Finset.Ico ℓ s).image P.πc ∪ P.chSet ℓ
    have hchS : ∀ η, P.chS ℓ η = ∑ x ∈ P.chSet ℓ, η x := fun η =>
      P.chS_eq (by by_cases hw : P.v ℓ ∈ W; exact Or.inr hw; exact Or.inl ⟨hC, hw⟩) η
    have hchlev : ∀ x ∈ P.chSet ℓ, x.2.2.val ≠ 0 := fun x hx => by
      unfold BPath.chSet at hx
      split_ifs at hx with hw
      · exact absurd hx (Finset.notMem_empty _)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have hm := (P.chain ℓ hC.2.1 hC.1 hC.2.2.1 hC.2.2.2 hw).2.1
        simp only [BPath.cc]
        rw [P.fi_val (by have := (Finset.mem_Icc.mp hj).2; omega)]
        have := (Finset.mem_Icc.mp hj).1
        omega
    have hπlev : ∀ u, (P.πc u).2.2.val = 0 := P.πc_lev
    have hsR : P.πc s ∉ R := fun h => by
      obtain ⟨u, hu, hue⟩ := Finset.mem_image.mp h
      have := P.πc_inj (by have := (Finset.mem_Ioc.mp hu).2; omega) (by omega) hue
      have := (Finset.mem_Ioc.mp hu).1
      omega
    have hsL : P.πc s ∉ L := fun h => by
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨u, hu, hue⟩ := Finset.mem_image.mp h
        have := P.πc_inj (by have := (Finset.mem_Ico.mp hu).2; omega) (by omega) hue
        have := (Finset.mem_Ico.mp hu).2
        omega
      · exact hchlev _ h (hπlev s)
    have hRL : Disjoint R L := Finset.disjoint_left.mpr fun x hxR hxL => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxR
      rcases Finset.mem_union.mp hxL with h | h
      · obtain ⟨u', hu', hue⟩ := Finset.mem_image.mp h
        have := P.πc_inj (by have := (Finset.mem_Ico.mp hu').2; omega)
          (by have := (Finset.mem_Ioc.mp hu).2; omega) hue
        have := (Finset.mem_Ico.mp hu').2
        have := (Finset.mem_Ioc.mp hu).1
        omega
      · exact hchlev _ h (hπlev u)
    have hdisj : Disjoint ((Finset.Ico ℓ s).image P.πc) (P.chSet ℓ) :=
      Finset.disjoint_left.mpr fun x hx hx' => by
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
        exact hchlev _ hx' (hπlev u)
    -- the rest of the observation of `ℓ` is the left form of the trek
    have hrest : ∀ η, η (P.πc ℓ) + P.πs (ℓ + 1) s η + P.chS ℓ η =
        η (P.πc s) + ∑ x ∈ L, η x := by
      intro η
      have e1 : η (P.πc ℓ) + P.πs (ℓ + 1) s η = P.πs ℓ s η := by
        unfold BPath.πs
        rw [Icc_insert_bot hlt.le, Finset.sum_insert (by simp)]
      rw [e1, P.πs_left hlt.le (by omega), hchS, Finset.sum_union hdisj]
      ring
    let K : ZMod 2 → ZMod 2 → ℝ≥0∞ := fun c c' =>
      q (P.πc s) 0 * (psum q R c * psum q L c') +
        q (P.πc s) 1 * (psum q R (c + 1) * psum q L (c' + 1))
    have hK : ∀ c c', ∑ η, prodW q η * ((if P.πs s e η = c then 1 else 0) *
        (if η (P.πc ℓ) + P.πs (ℓ + 1) s η + P.chS ℓ η = c' then 1 else 0)) = K c c' := by
      intro c c'
      simp only [K]
      rw [← trek_sum q (P.πc s) R L hsR hsL hRL c c']
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [hrest, P.πs_right (le_refl _ |>.trans hs) (by omega)]
    have hMe : P.Me q e = mul2 K (P.Me q (ℓ - 1)) := by
      funext c b
      unfold mul2
      have hint : ∀ η : V × PK V → ZMod 2,
          prodW q η * ((if P.πs s e η = c then 1 else 0) *
            ((if P.πs 0 (P.fT 0) η = b then 1 else 0) *
              ∏ t ∈ P.coll e, (if P.oη t η = 0 then 1 else 0))) =
          ∑ c' : ZMod 2, prodW q η *
            (((if P.πs (P.srcL (ℓ - 1)) (ℓ - 1) η = c' then 1 else 0) *
              ((if P.πs 0 (P.fT 0) η = b then 1 else 0) *
                ∏ t ∈ P.coll (ℓ - 1), (if P.oη t η = 0 then 1 else 0))) *
            ((if P.πs s e η = c then 1 else 0) *
              (if η (P.πc ℓ) + P.πs (ℓ + 1) s η + P.chS ℓ η = c' then 1 else 0))) := by
        intro η
        rw [hcoll, Finset.prod_insert hnot]
        have ho : P.oη ℓ η = P.πs (P.srcL (ℓ - 1)) (ℓ - 1) η +
            (η (P.πc ℓ) + P.πs (ℓ + 1) s η + P.chS ℓ η) := by
          unfold BPath.oη
          rw [hfs]
          ring
        rw [ho, ind_zero_split]
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ => ?_
        ring
      unfold BPath.Me
      rw [Finset.sum_congr rfl (fun η _ => hint η), Finset.sum_comm, ZMod2.univ_eq,
        Finset.sum_pair (by decide)]
      have hsplit : ∀ c' : ZMod 2, ∑ η, prodW q η *
          (((if P.πs (P.srcL (ℓ - 1)) (ℓ - 1) η = c' then 1 else 0) *
            ((if P.πs 0 (P.fT 0) η = b then 1 else 0) *
              ∏ t ∈ P.coll (ℓ - 1), (if P.oη t η = 0 then 1 else 0))) *
          ((if P.πs s e η = c then 1 else 0) *
            (if η (P.πc ℓ) + P.πs (ℓ + 1) s η + P.chS ℓ η = c' then 1 else 0))) =
          P.Me q (ℓ - 1) c' b * K c c' := by
        intro c'
        rw [sum_prodW_mul q (below V ℓ) _ _ ?_ ?_, ← hK c c']
        · rfl
        · refine DepOn.mul (DepOn.ind (P.rd_πs (by omega) (by omega)) _)
            (DepOn.mul (DepOn.ind (P.rd_πs (by omega) (by omega)) _)
              (DepOn.prod _ _ fun t ht => DepOn.ind (P.rd_oη ?_ (by omega) hd1) _))
          · have := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
            omega
        · refine DepOn.mul (DepOn.ind (P.rd_πs_above (by omega) (by omega)) _)
            (DepOn.ind (RdOn.add (RdOn.add (RdOn.coord ?_)
              (P.rd_πs_above (by omega) (by omega))) (P.rd_chS_above le_rfl (by omega))) _)
          exact Finset.mem_compl.mpr fun h => by
            have := mem_below.mp h
            rw [P.πc_pos (by omega)] at this
            omega
      rw [hsplit, hsplit, mul_comm (P.Me q (ℓ - 1) 0 b), mul_comm (P.Me q (ℓ - 1) 1 b)]
      rfl
    rw [hMe, det2_mul _ _ (fun c c' => ?_) (P.Me_ne_top q (ℓ - 1))]
    · refine mul_ne_zero ?_ (ih (ℓ - 1) (by omega) (by omega) hd1)
      refine det2_trek q (P.πc s) R L (hq.pos s (by omega)).1 (hq.pos s (by omega)).2 ?_ ?_
      · refine bias_psum q R fun x hx => ?_
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hu
        refine hq.noisy u (by omega) (Or.inl ⟨by omega, ?_⟩)
        exact P.srcL_run e (u - 1) (by omega) (by omega)
      · refine bias_psum q L fun x hx => ?_
        rcases Finset.mem_union.mp hx with h | h
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hu
          exact hq.noisy u (by omega) (Or.inr (P.left_run e u h1 h2))
        · unfold BPath.chSet at h
          split_ifs at h with hw
          · exact absurd h (Finset.notMem_empty _)
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
            exact hq.chain ℓ ⟨hC, hw⟩ j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
    · exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ((q _).apply_ne_top _)
        (ENNReal.mul_ne_top (psum_ne_top q R c) (psum_ne_top q L c')),
        ENNReal.mul_ne_top ((q _).apply_ne_top _)
          (ENNReal.mul_ne_top (psum_ne_top q R _) (psum_ne_top q L _))⟩

end induction

/-! ## Lemma P -/

section lemmaP

variable {G : DAG V} {X Y W : Finset V} {w0 : V} (P : BPath G X Y W w0) (U : Finset V)

/-- The noise law is biased. -/
lemma noise_ne : Hedge.PM.noise 0 ≠ Hedge.PM.noise 1 := by
  intro h
  have h1 := Hedge.PM.noise_pos 1
  have ht : Hedge.PM.noise 1 ≠ ⊤ := PMF.apply_ne_top _ _
  have e := Hedge.PM.noise_ratio
  rw [h] at e
  have : (1 : ℝ≥0∞) * Hedge.PM.noise 1 = 3 * Hedge.PM.noise 1 := by rw [one_mul]; exact e
  have := (ENNReal.mul_left_inj h1 ht).mp this
  norm_num at this

/-- The fair coin is positive. -/
lemma fair_pos (x : ZMod 2) : fair x ≠ 0 := by
  unfold fair
  rw [PMF.uniformOfFintype_apply]
  simp

/-- The coordinates of the nodes of `W` that are not observations of colliders: they
carry fair coins that no bit reads. -/
noncomputable def BPath.inactW : Finset (V × PK V) :=
  open Classical in (W ×ˢ Finset.univ).filter (fun e => ¬ P.πRole e ∧ ¬ P.chRole e)

open Classical in
/-- Membership in `inactW`. -/
lemma BPath.mem_inactW {e : V × PK V} :
    e ∈ P.inactW ↔ e.1 ∈ W ∧ ¬ P.πRole e ∧ ¬ P.chRole e := by
  unfold BPath.inactW
  rw [Finset.mem_filter, Finset.mem_product]
  simp

/-- A coordinate without a role has no inputs. -/
lemma BPath.inp_inactive {e : V × PK V} (h1 : ¬ P.πRole e) (h2 : ¬ P.chRole e) :
    P.inp e = ∅ := by
  classical
  unfold BPath.inp
  rw [if_neg h1, if_neg h2]

/-- A coordinate without a role has a fair coin. -/
lemma BPath.law_inactive {e : V × PK V} (h1 : ¬ P.πRole e) (h2 : ¬ P.chRole e) :
    P.law U e = fair := by
  classical
  unfold BPath.law
  rw [if_neg h1, if_neg h2]

/-- **The observation of a collider** in the noise terms. -/
theorem bit_obs (p : Assignment (α := fun _ : V => PK V → ZMod 2) (Finset.univ : Finset V))
    {t : ℕ} (ht : P.isC t) : pv p (P.obs t) = P.oη t (nmap (chanSpec P U) p) := by
  classical
  obtain ⟨h0, htk, hd1, hd2⟩ := ht
  have ht1 : t + 1 < P.k := by
    rcases Nat.lt_or_ge (t + 1) P.k with h | h
    · exact h
    · have : t = P.k - 1 := by omega
      rw [this, P.last] at hd2
      exact absurd hd2 (by decide)
  have hcoll := bit_coll P U p ⟨h0, htk, hd1, hd2⟩
  rw [bit_end P U p (by omega) hd1, bit_left P U p ht1 (Or.inr (by simpa using hd2))] at hcoll
  unfold BPath.obs BPath.oη BPath.chS
  by_cases hw : P.v t ∈ W
  · rw [if_pos hw, if_pos hw, hcoll]
    ring
  · rw [if_neg hw, if_neg hw]
    have hc := P.chain t htk h0 hd1 hd2 hw
    rw [bit_chain P U p ⟨⟨h0, htk, hd1, hd2⟩, hw⟩ (P.m t) hc.1 le_rfl, hcoll]
    ring

/-- The observed coordinate of a collider is a coordinate of a node of `W`. -/
lemma BPath.obs_W {t : ℕ} (ht : P.isC t) : (P.obs t).1 ∈ W := by
  classical
  unfold BPath.obs
  by_cases hw : P.v t ∈ W
  · rw [if_pos hw]; exact hw
  · rw [if_neg hw]
    exact (P.chain t ht.2.1 ht.1 ht.2.2.1 ht.2.2.2 hw).2.2.2.2.1

/-- **The event on `W`.** Every coordinate of `W` is `0` exactly when every collider
observes `0` and every coordinate of `W` without a role is `0`. -/
theorem W_event (p : Assignment (α := fun _ : V => PK V → ZMod 2) (Finset.univ : Finset V)) :
    (∀ w ∈ W, p ⟨w, Finset.mem_univ w⟩ = 0) ↔
      (∀ t ∈ P.coll (P.k - 1), P.oη t (nmap (chanSpec P U) p) = 0) ∧
        (∀ e ∈ P.inactW, nmap (chanSpec P U) p e = 0) := by
  classical
  have hkn := P.hkn
  have hk := P.hk
  have hin : ∀ e ∈ P.inactW, nmap (chanSpec P U) p e = pv p e := fun e he => by
    obtain ⟨-, h1, h2⟩ := P.mem_inactW.mp he
    rw [pv_eq P U p e, P.inp_inactive h1 h2, Finset.sum_empty, add_zero]
  constructor
  · intro h
    refine ⟨fun t ht => ?_, fun e he => ?_⟩
    · have hC := (Finset.mem_filter.mp ht).2
      rw [← bit_obs P U p hC]
      exact congrFun (h _ (P.obs_W hC)) _
    · rw [hin e he]
      exact congrFun (h _ (P.mem_inactW.mp he).1) _
  · rintro ⟨h1, h2⟩ w hw
    funext κ
    show pv p (w, κ) = 0
    by_cases hπ : P.πRole (w, κ)
    · obtain ⟨hb, ha, hwv⟩ := hπ
      dsimp only at hb ha hwv
      have hwv' : P.v κ.1.val = w := hwv.symm
      obtain ⟨h0, hd1, hd2⟩ := P.W_coll κ.1.val ha (hwv' ▸ hw)
      have hC : P.isC κ.1.val := ⟨h0, ha, hd1, hd2⟩
      have hte : (w, κ) = P.obs κ.1.val := by
        unfold BPath.obs
        rw [if_pos (hwv' ▸ hw)]
        simp only [BPath.πc]
        refine Prod.ext hwv (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        · show κ.1.val = (P.fi κ.1.val).val
          rw [P.fi_val (by omega)]
        · show κ.2.val = (P.fi 0).val
          rw [P.fi_val P.card_pos]; exact hb
      have hmem : κ.1.val ∈ P.coll (P.k - 1) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hC⟩
        rcases Nat.lt_or_ge κ.1.val (P.k - 1) with h | h
        · exact h
        · have : κ.1.val = P.k - 1 := by omega
          rw [this, P.last] at hd2
          exact absurd hd2 (by decide)
      rw [hte, bit_obs P U p hC]
      exact h1 _ hmem
    by_cases hch : P.chRole (w, κ)
    · obtain ⟨hb0, hc, hbm, hwc⟩ := hch
      dsimp only at hb0 hc hbm hwc
      have hcc := P.chain κ.1.val hc.1.2.1 hc.1.1 hc.1.2.2.1 hc.1.2.2.2 hc.2
      have hbm' : κ.2.val = P.m κ.1.val := by
        by_contra hne
        exact hcc.2.2.2.2.2.1 κ.2.val (by omega) (hwc ▸ hw)
      have hte : (w, κ) = P.obs κ.1.val := by
        unfold BPath.obs
        rw [if_neg hc.2]
        simp only [BPath.cc]
        refine Prod.ext (by rw [← hbm']; exact hwc) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        · show κ.1.val = (P.fi κ.1.val).val
          rw [P.fi_val (by have := hc.1.2.1; omega)]
        · show κ.2.val = (P.fi (P.m κ.1.val)).val
          rw [P.fi_val (by have := hcc.2.1; omega), hbm']
      have hmem : κ.1.val ∈ P.coll (P.k - 1) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hc.1⟩
        rcases Nat.lt_or_ge κ.1.val (P.k - 1) with h | h
        · exact h
        · have hd2 := hc.1.2.2.2
          have : κ.1.val = P.k - 1 := by have := hc.1.2.1; omega
          rw [this, P.last] at hd2
          exact absurd hd2 (by decide)
      rw [hte, bit_obs P U p hc.1]
      exact h1 _ hmem
    · have he : (w, κ) ∈ P.inactW := P.mem_inactW.mpr ⟨hw, hπ, hch⟩
      rw [← hin _ he]
      exact h2 _ he

/-- The forms of the path read only coordinates with a role. -/
lemma BPath.rd_πs_role {a b : ℕ} (hb : b < P.k) : RdOn P.inactWᶜ (P.πs a b) :=
  RdOn.sum _ _ fun u hu => Finset.mem_compl.mpr fun h =>
    (P.mem_inactW.mp h).2.1 (P.πRole_πc (by have := (Finset.mem_Icc.mp hu).2; omega))

lemma BPath.rd_oη_role {t : ℕ} (ht : P.isC t) : RdOn P.inactWᶜ (P.oη t) := by
  classical
  obtain ⟨h0, htk, hd1, hd2⟩ := ht
  have ht1 : t + 1 < P.k := by
    rcases Nat.lt_or_ge (t + 1) P.k with h | h
    · exact h
    · have : t = P.k - 1 := by omega
      rw [this, P.last] at hd2
      exact absurd hd2 (by decide)
  unfold BPath.oη
  refine RdOn.add (RdOn.add (RdOn.add (RdOn.coord ?_) (P.rd_πs_role (by omega)))
    (P.rd_πs_role (P.fT_spec ht1).2.1)) ?_
  · exact Finset.mem_compl.mpr fun h => (P.mem_inactW.mp h).2.1 (P.πRole_πc htk)
  · intro η η' h
    unfold BPath.chS
    split_ifs with hw
    · rfl
    · refine Finset.sum_congr rfl fun j hj => h _ (Finset.mem_compl.mpr fun h' => ?_)
      exact (P.mem_inactW.mp h').2.2 (P.chRole_cc ⟨⟨h0, htk, hd1, hd2⟩, hw⟩
        (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)

/-- Equivalent conditions give the same indicator. -/
lemma ite_iff_one {A B : Prop} [Decidable A] [Decidable B] (h : A ↔ B) :
    (if A then (1 : ℝ≥0∞) else 0) = if B then 1 else 0 := by
  by_cases hA : A
  · rw [if_pos hA, if_pos (h.mp hA)]
  · rw [if_neg hA, if_neg (fun hB => hA (h.mpr hB))]

/-- The event of Lemma P in the noise terms. -/
noncomputable def BPath.Hη (d0 τ : ZMod 2) (η : V × PK V → ZMod 2) : ℝ≥0∞ :=
  (if ∀ e ∈ P.inactW, η e = 0 then 1 else 0) *
    ((if P.πs (P.srcL (P.k - 1)) (P.k - 1) η = d0 then 1 else 0) *
      ((if P.πs 0 (P.fT 0) η = τ then 1 else 0) *
        ∏ t ∈ P.coll (P.k - 1), (if P.oη t η = 0 then 1 else 0)))

/-- **Lemma P.** With the latents as roots and `W` outside `X`, under every `do(x)` the
2×2 matrix of the bit `δ` of position `k − 1` and the bit of `y₀`, on the event that every
coordinate of every node of `W` is `0`, has a nonzero determinant: the path channel carries
`δ` to `y₀`. -/
theorem lemmaP (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hWX : Disjoint W X)
    (xγ : Assignment (α := fun _ : V => PK V → ZMod 2) X) :
    det2 (fun d0 τ => ∑' p, (doModel (BN (chanSpec P U)) X xγ).fullJoint p *
      (if pv p (P.πc (P.k - 1)) = d0 ∧ pv p (P.πc 0) = τ ∧
        ∀ w ∈ W, p ⟨w, Finset.mem_univ w⟩ = 0 then 1 else 0)) ≠ 0 := by
  classical
  have hkn := P.hkn
  have hk := P.hk
  let S := chanSpec P U
  let q := lawDo S X xγ
  -- no node of `X` has inputs, and the roles avoid `X`
  have hrole : ∀ e, (P.πRole e ∨ P.chRole e) → e.1 ∉ X := by
    rintro e (⟨-, ha, he⟩ | ⟨-, hc, hb, he⟩)
    · rw [he]; exact P.notX _ ha.le
    · rw [he]
      exact (P.chain _ hc.1.2.1 hc.1.1 hc.1.2.2.1 hc.1.2.2.2 hc.2).2.2.2.2.2.2 _ hb
  have hX : ∀ v ∈ X, ∀ c, S.inp v c = ∅ := fun v hv c => by
    show P.inp (v, c) = ∅
    refine P.inp_inactive (fun h => hrole (v, c) (Or.inl h) hv)
      (fun h => hrole (v, c) (Or.inr h) hv)
  have hqe : ∀ e, (P.πRole e ∨ P.chRole e) → q e = P.law U e := fun e he => by
    show lawDo S X xγ e = _
    unfold lawDo
    rw [dif_neg (hrole e he)]
    rfl
  -- the laws are good
  have hgood : P.GoodLaw q := by
    refine ⟨fun u hu => ?_, fun u hu hin => ?_, fun t ht j hj hjm => ?_⟩
    · rw [hqe _ (Or.inl (P.πRole_πc hu)), P.law_πc U hu]
      split_ifs
      · exact ⟨fair_pos 0, fair_pos 1⟩
      · exact ⟨Hedge.PM.noise_pos 0, Hedge.PM.noise_pos 1⟩
    · rw [hqe _ (Or.inl (P.πRole_πc hu)), P.law_πc U hu]
      have hU : P.v u ∉ U := by
        intro hU
        rcases hin with ⟨h0, hd⟩ | hd
        · have e := P.fwd (u - 1) (by omega) hd
          rw [show u - 1 + 1 = u by omega] at e
          exact hroot _ hU _ e
        · exact hroot _ hU _ (P.bwd u hu hd)
      rw [if_neg hU]
      exact noise_ne
    · rw [hqe _ (Or.inr (P.chRole_cc ht hj hjm)), P.law_cc U ht hj hjm]
      exact noise_ne
  -- the event in the noise terms
  have hev : ∀ (d0 τ : ZMod 2) p,
      (if pv p (P.πc (P.k - 1)) = d0 ∧ pv p (P.πc 0) = τ ∧
        ∀ w ∈ W, p ⟨w, Finset.mem_univ w⟩ = 0 then (1 : ℝ≥0∞) else 0) =
      P.Hη d0 τ (nmap S p) := by
    intro d0 τ p
    have hiff : (pv p (P.πc (P.k - 1)) = d0 ∧ pv p (P.πc 0) = τ ∧
        ∀ w ∈ W, p ⟨w, Finset.mem_univ w⟩ = 0) ↔
        ((∀ e ∈ P.inactW, nmap S p e = 0) ∧
          (P.πs (P.srcL (P.k - 1)) (P.k - 1) (nmap S p) = d0 ∧
            P.πs 0 (P.fT 0) (nmap S p) = τ ∧
              ∀ t ∈ P.coll (P.k - 1), P.oη t (nmap S p) = 0)) := by
      rw [bit_end P U p (by omega) P.last, bit_left P U p hk (Or.inl rfl), W_event P U p]
      tauto
    unfold BPath.Hη
    rw [Finset.prod_boole, ite_zero_mul_ite_zero, ite_zero_mul_ite_zero, ite_zero_mul_ite_zero,
      one_mul, one_mul, one_mul]
    exact ite_iff_one hiff
  -- the matrix is `C · Me`
  let C := ∏ e ∈ P.inactW, q e 0
  have hmat : (fun d0 τ => ∑' p, (doModel (BN S) X xγ).fullJoint p *
      (if pv p (P.πc (P.k - 1)) = d0 ∧ pv p (P.πc 0) = τ ∧
        ∀ w ∈ W, p ⟨w, Finset.mem_univ w⟩ = 0 then 1 else 0)) =
      fun d0 τ => C * P.Me q (P.k - 1) d0 τ := by
    funext d0 τ
    simp_rw [joint_do_BN S X xγ hX, hev d0 τ]
    refine (tsum_nmap S (fun η => prodW q η * P.Hη d0 τ η)).trans ?_
    have hZ : DepOn P.inactW (fun η => if ∀ e ∈ P.inactW, η e = 0 then (1 : ℝ≥0∞) else 0) :=
      fun η η' h => ite_iff_one
        ⟨fun h' e he => (h e he) ▸ h' e he, fun h' e he => (h e he).symm ▸ h' e he⟩
    have hMain : DepOn P.inactWᶜ (fun η =>
        (if P.πs (P.srcL (P.k - 1)) (P.k - 1) η = d0 then (1 : ℝ≥0∞) else 0) *
          ((if P.πs 0 (P.fT 0) η = τ then 1 else 0) *
            ∏ t ∈ P.coll (P.k - 1), (if P.oη t η = 0 then 1 else 0))) :=
      DepOn.mul (DepOn.ind (P.rd_πs_role (by omega)) _)
        (DepOn.mul (DepOn.ind (P.rd_πs_role (P.fT_spec hk).2.1) _)
          (DepOn.prod (P.coll (P.k - 1)) (fun t η => if P.oη t η = 0 then (1 : ℝ≥0∞) else 0)
            fun t ht => DepOn.ind (P.rd_oη_role (P.isC_of_mem_coll ht)) _))
    unfold BPath.Hη
    rw [sum_prodW_mul q P.inactW _ _ hZ hMain, sum_prodW_zero_on]
    rfl
  have hC0 : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e he => by
    obtain ⟨hp, h1, h2⟩ := Finset.mem_filter.mp he
    have heX : e.1 ∉ X := Finset.disjoint_left.mp hWX (Finset.mem_product.mp hp).1
    show lawDo S X xγ e 0 ≠ 0
    unfold lawDo
    rw [dif_neg heX]
    show P.law U e 0 ≠ 0
    rw [P.law_inactive U h1 h2]
    exact fair_pos 0
  have hCt : C ≠ ⊤ := ENNReal.prod_ne_top fun e _ => PMF.apply_ne_top _ _
  rw [hmat]
  have hdet : det2 (fun d0 τ => C * P.Me q (P.k - 1) d0 τ) =
      C.toReal ^ 2 * det2 (P.Me q (P.k - 1)) := by
    unfold det2
    simp only [ENNReal.toReal_mul]
    ring
  rw [hdet]
  exact mul_ne_zero (pow_ne_zero _ (ENNReal.toReal_ne_zero.mpr ⟨hC0, hCt⟩))
    (P.det_Me q hgood (P.k - 1) (by omega) P.last)

end lemmaP

end Idc
