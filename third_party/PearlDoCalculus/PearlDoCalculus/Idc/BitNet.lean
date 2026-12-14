/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Hedge.Complete

/-!
# Independent bits, 2×2 matrices and bit networks

Case 2 of the completeness of IDC adds a *path channel* to the hedge models
(`docs/design-idc.md`, "Part B, step 3", step 5): every node gets extra bits, each the sum
of some bits of its parents plus its own independent noise. Lemma P says that this
channel carries the bit `δ` at the start of the path to the end `y₀`. This file holds the
general tools; nothing here is about paths.

**How.**

1. *Independent bits* (`prodW`, `sum_prodW_mul`, `sum_prodW_eq`). A family of laws
   `q e` on `ZMod 2`, one per coordinate `e : I`, gives the product weight
   `prodW q η = ∏ e, q e (η e)` on `I → ZMod 2`. If `F` reads only coordinates in `A` and
   `G` only coordinates outside `A`, the weighted sum of `F · G` is the product of the
   weighted sums (independence, through `Equiv.piEquivPiSubtypeProd`).
2. *Sums of independent bits* (`psum`, `psum_insert`, `bias_psum`). The law of
   `Σ_{e ∈ S} η e`. If every `q e` with `e ∈ S` is biased (`q e 0 ≠ q e 1`), so is the
   sum: its bias is the product of the biases.
3. *2×2 matrices* (`det2`, `det2_mul`, `trek_sum`, `det2_trek`). A function
   `ZMod 2 → ZMod 2 → ℝ≥0∞` with finite entries has the real determinant `det2`, and the
   determinant of a product is the product of the determinants. A *trek* is a source
   coordinate `s` with two disjoint sets `R`, `L` of noise coordinates; the joint weight of
   `η s + Σ_R η` and `η s + Σ_L η` is a 2×2 matrix with determinant
   `q s 0 · q s 1 · (R₀² − R₁²) · (L₀² − L₁²)` (`trek_sum`, `det2_trek`), which is not `0`
   when `q s` is positive and `R`, `L` are biased.
4. *Bit networks* (`BitSpec`, `BN`, `nmap`, `joint_BN`, `nmap_bijective`, `joint_do_BN`).
   A causal model on `G` whose value at every node is a vector `K → ZMod 2`: the bit
   `(v, c)` is the sum of the input bits `inp v c` (bits of parents of `v`) plus noise with
   law `law v c`. Its joint weight is `prodW` of the noise map `nmap`, which sends an
   assignment to its noise terms and is a bijection (inputs come from parents, so it is
   triangular in the rank). The same holds under `do(x)` when no node of `X` has inputs,
   with the laws of the coordinates of `X` replaced by point masses.

**Main results.** `Idc.sum_prodW_mul`, `Idc.sum_prodW_eq`, `Idc.psum_insert`,
`Idc.bias_psum`, `Idc.det2_mul`, `Idc.trek_sum`, `Idc.det2_trek`, `Idc.BN`,
`Idc.joint_BN`, `Idc.nmap_bijective`, `Idc.joint_do_BN`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus
open scoped ENNReal

namespace Idc

/-! ## Independent bits -/

section prodmeasure

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The product weight of independent bits with laws `q e`. -/
noncomputable def prodW (q : I → PMF (ZMod 2)) (η : I → ZMod 2) : ℝ≥0∞ := ∏ e, q e (η e)

/-- `F` reads only the coordinates in `A`. -/
def DepOn (A : Finset I) (F : (I → ZMod 2) → ℝ≥0∞) : Prop :=
  ∀ η η' : I → ZMod 2, (∀ e ∈ A, η e = η' e) → F η = F η'

/-- The sum of a law over `ZMod 2` is `1`. -/
lemma sum_pmf (p : PMF (ZMod 2)) : ∑ x, p x = 1 := by
  have h := p.tsum_coe
  rwa [tsum_fintype] at h

/-- The weights sum to `1`. -/
lemma sum_prodW (q : I → PMF (ZMod 2)) : ∑ η, prodW q η = 1 := by
  unfold prodW
  rw [← Fintype.prod_sum (fun e x => q e x)]
  exact Finset.prod_eq_one fun e _ => sum_pmf (q e)

/-- A weighted sum of an indicator is finite. -/
lemma sum_prodW_ind_le (q : I → PMF (ZMod 2)) (P : (I → ZMod 2) → Prop) [DecidablePred P] :
    ∑ η, prodW q η * (if P η then 1 else 0) ≤ 1 := by
  calc ∑ η, prodW q η * (if P η then 1 else 0) ≤ ∑ η, prodW q η :=
        Finset.sum_le_sum fun η _ => by
          split_ifs
          · rw [mul_one]
          · simp
    _ = 1 := sum_prodW q

/-- **Independence.** If `F` reads only coordinates in `A` and `G` only coordinates outside
`A`, the weighted sum of `F · G` is the product of the weighted sums. -/
theorem sum_prodW_mul (q : I → PMF (ZMod 2)) (A : Finset I) (F G : (I → ZMod 2) → ℝ≥0∞)
    (hF : DepOn A F) (hG : DepOn Aᶜ G) :
    ∑ η, prodW q η * (F η * G η) =
      (∑ η, prodW q η * F η) * (∑ η, prodW q η * G η) := by
  let eqv := Equiv.piEquivPiSubtypeProd (fun i => i ∈ A) (fun _ => ZMod 2)
  let m : ({i // i ∈ A} → ZMod 2) → ({i // i ∉ A} → ZMod 2) → (I → ZMod 2) :=
    fun f g => eqv.symm (f, g)
  have hm1 : ∀ f g i (h : i ∈ A), m f g i = f ⟨i, h⟩ := fun f g i h => by
    simp [m, eqv, Equiv.piEquivPiSubtypeProd, h]
  have hm2 : ∀ f g i (h : i ∉ A), m f g i = g ⟨i, h⟩ := fun f g i h => by
    simp [m, eqv, Equiv.piEquivPiSubtypeProd, h]
  have hsplit : ∀ H : (I → ZMod 2) → ℝ≥0∞, ∑ η, H η = ∑ f, ∑ g, H (m f g) := by
    intro H
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv eqv _ _ (fun η => by
      show H η = H (eqv.symm (eqv η))
      rw [Equiv.symm_apply_apply]))
  let a : ({i // i ∈ A} → ZMod 2) → ℝ≥0∞ := fun f => ∏ i : {i // i ∈ A}, q i (f i)
  let b : ({i // i ∉ A} → ZMod 2) → ℝ≥0∞ := fun g => ∏ i : {i // i ∉ A}, q i (g i)
  have hw : ∀ f g, prodW q (m f g) = a f * b g := by
    intro f g
    unfold prodW
    rw [← Finset.prod_mul_prod_compl A, Finset.prod_subtype A (fun _ => Iff.rfl),
      Finset.prod_subtype Aᶜ (p := fun i => i ∉ A) (fun _ => Finset.mem_compl)]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by rw [hm1 f g i.1 i.2]
    · exact Finset.prod_congr rfl fun i _ => by rw [hm2 f g i.1 i.2]
  have hF' : ∀ f g, F (m f g) = F (m f 0) := fun f g =>
    hF _ _ fun i hi => by rw [hm1 f g i hi, hm1 f 0 i hi]
  have hG' : ∀ f g, G (m f g) = G (m 0 g) := fun f g =>
    hG _ _ fun i hi => by
      have hi' : i ∉ A := Finset.mem_compl.mp hi
      rw [hm2 f g i hi', hm2 0 g i hi']
  have ha : ∑ f, a f = 1 := by
    rw [← Fintype.prod_sum (fun (i : {i // i ∈ A}) x => q i x)]
    exact Finset.prod_eq_one fun e _ => sum_pmf (q e)
  have hb : ∑ g, b g = 1 := by
    rw [← Fintype.prod_sum (fun (i : {i // i ∉ A}) x => q i x)]
    exact Finset.prod_eq_one fun e _ => sum_pmf (q e)
  rw [hsplit, hsplit (fun η => prodW q η * F η), hsplit (fun η => prodW q η * G η)]
  simp only [hw, hF', hG']
  have e1 : ∑ f, ∑ g, a f * b g * (F (m f 0) * G (m 0 g)) =
      (∑ f, a f * F (m f 0)) * (∑ g, b g * G (m 0 g)) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by ring
  have e2 : ∑ f, ∑ g, a f * b g * F (m f 0) = ∑ f, a f * F (m f 0) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hb, mul_one]
  have e3 : ∑ f, ∑ g, a f * b g * G (m 0 g) = ∑ g, b g * G (m 0 g) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, ha, one_mul]
  rw [e1, e2, e3]

/-- **One coordinate.** The weight of `η e = c` is `q e c`. -/
lemma sum_prodW_eq (q : I → PMF (ZMod 2)) (e : I) (c : ZMod 2) :
    ∑ η, prodW q η * (if η e = c then 1 else 0) = q e c := by
  let h : I → ZMod 2 → ℝ≥0∞ := fun i x => q i x * (if i = e then (if x = c then 1 else 0) else 1)
  have hη : ∀ η : I → ZMod 2, prodW q η * (if η e = c then 1 else 0) = ∏ i, h i (η i) := by
    intro η
    unfold prodW
    simp only [h]
    rw [Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ e (fun i => if η i = c then (1 : ℝ≥0∞) else 0),
      if_pos (Finset.mem_univ e)]
  rw [Finset.sum_congr rfl (fun η _ => hη η), ← Fintype.prod_sum h,
    Finset.prod_eq_single e]
  · simp [h]
  · intro i _ hi
    simp only [h, if_neg hi, mul_one]
    exact sum_pmf (q i)
  · intro he
    exact absurd (Finset.mem_univ e) he

end prodmeasure

/-! ## Sums of independent bits -/

section psum

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The law of the sum `Σ_{e ∈ S} η e`. -/
noncomputable def psum (q : I → PMF (ZMod 2)) (S : Finset I) (t : ZMod 2) : ℝ≥0∞ :=
  ∑ η, prodW q η * (if ∑ e ∈ S, η e = t then 1 else 0)

/-- The law of a sum is finite. -/
lemma psum_ne_top (q : I → PMF (ZMod 2)) (S : Finset I) (t : ZMod 2) : psum q S t ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (sum_prodW_ind_le q _)

/-- Splitting a sum of two bits by the value of the first. -/
lemma ind_add (a b t : ZMod 2) :
    (if a + b = t then (1 : ℝ≥0∞) else 0) =
      ∑ x : ZMod 2, (if a = x then 1 else 0) * (if b = t + x then 1 else 0) := by
  rw [ZMod2.univ_eq, Finset.sum_pair (by decide)]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases ZMod2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases ZMod2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases ZMod2.eq_zero_or_eq_one t with rfl | rfl <;> simp [h01, h01.symm, h11]

/-- `η e` and the sum over a set without `e` are independent. -/
lemma sum_prodW_coord_mul (q : I → PMF (ZMod 2)) {S : Finset I} {e : I} (he : e ∉ S)
    (x : ZMod 2) (G : (I → ZMod 2) → ℝ≥0∞) (hG : DepOn S G) :
    ∑ η, prodW q η * ((if η e = x then 1 else 0) * G η) = q e x * ∑ η, prodW q η * G η := by
  rw [sum_prodW_mul q {e} _ G (fun η η' h => by rw [h e (Finset.mem_singleton_self e)])
    (fun η η' h => hG η η' fun i hi => h i (Finset.mem_compl.mpr fun hi' => by
      rw [Finset.mem_singleton.mp hi'] at hi
      exact he hi)), sum_prodW_eq]

/-- **One more bit in the sum.** -/
lemma psum_insert (q : I → PMF (ZMod 2)) {S : Finset I} {e : I} (he : e ∉ S) (t : ZMod 2) :
    psum q (insert e S) t = q e 0 * psum q S t + q e 1 * psum q S (t + 1) := by
  unfold psum
  have h : ∀ η : I → ZMod 2, prodW q η * (if ∑ i ∈ insert e S, η i = t then 1 else 0) =
      ∑ x : ZMod 2, prodW q η * ((if η e = x then 1 else 0) *
        (if ∑ i ∈ S, η i = t + x then 1 else 0)) := by
    intro η
    rw [Finset.sum_insert he, ind_add, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun η _ => h η), Finset.sum_comm, ZMod2.univ_eq,
    Finset.sum_pair (by decide), add_zero,
    sum_prodW_coord_mul q he 0 _ (fun η η' h' => by
      rw [Finset.sum_congr rfl (fun i hi => h' i hi)]),
    sum_prodW_coord_mul q he 1 _ (fun η η' h' => by
      rw [Finset.sum_congr rfl (fun i hi => h' i hi)])]

/-- The law of the empty sum. -/
lemma psum_empty (q : I → PMF (ZMod 2)) (t : ZMod 2) :
    psum q ∅ t = if (0 : ZMod 2) = t then 1 else 0 := by
  unfold psum
  simp only [Finset.sum_empty]
  calc _ = (∑ η, prodW q η) * (if (0 : ZMod 2) = t then 1 else 0) := (Finset.sum_mul _ _ _).symm
    _ = _ := by rw [sum_prodW, one_mul]

/-- The real bias of a law on `ZMod 2`, written for a function. -/
noncomputable def bias (p : ZMod 2 → ℝ≥0∞) : ℝ := (p 0).toReal - (p 1).toReal

/-- **A sum of biased bits is biased.** -/
theorem bias_psum (q : I → PMF (ZMod 2)) (S : Finset I) (hS : ∀ e ∈ S, q e 0 ≠ q e 1) :
    bias (psum q S) ≠ 0 := by
  induction S using Finset.induction_on with
  | empty =>
    unfold bias
    rw [psum_empty, psum_empty, if_pos rfl, if_neg (by decide)]
    simp
  | insert e S he ih =>
    have ih' := ih (fun i hi => hS i (Finset.mem_insert_of_mem hi))
    have hq : q e 0 ≠ q e 1 := hS e (Finset.mem_insert_self e S)
    unfold bias at ih' ⊢
    rw [psum_insert q he, psum_insert q he, show (1 : ZMod 2) + 1 = 0 from rfl, zero_add]
    have t0 := (q e).apply_ne_top 0
    have t1 := (q e).apply_ne_top 1
    have p0 := psum_ne_top q S 0
    have p1 := psum_ne_top q S 1
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top t0 p0) (ENNReal.mul_ne_top t1 p1),
      ENNReal.toReal_add (ENNReal.mul_ne_top t0 p1) (ENNReal.mul_ne_top t1 p0),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hq' : (q e 0).toReal - (q e 1).toReal ≠ 0 := by
      intro h
      exact hq ((ENNReal.toReal_eq_toReal_iff' t0 t1).mp (sub_eq_zero.mp h))
    have e : (q e 0).toReal * (psum q S 0).toReal + (q e 1).toReal * (psum q S 1).toReal -
        ((q e 0).toReal * (psum q S 1).toReal + (q e 1).toReal * (psum q S 0).toReal) =
        ((q e 0).toReal - (q e 1).toReal) * ((psum q S 0).toReal - (psum q S 1).toReal) := by
      ring
    rw [e]
    exact mul_ne_zero hq' ih'

/-- The two values of a sum add up to `1`. -/
lemma psum_add (q : I → PMF (ZMod 2)) (S : Finset I) : psum q S 0 + psum q S 1 = 1 := by
  unfold psum
  rw [← Finset.sum_add_distrib]
  conv_rhs => rw [← sum_prodW q]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← mul_add]
  rcases ZMod2.eq_zero_or_eq_one (∑ e ∈ S, η e) with h | h <;> simp [h]

end psum

/-! ## 2×2 matrices -/

section det2

/-- The real determinant of a 2×2 matrix indexed by `ZMod 2`. -/
noncomputable def det2 (M : ZMod 2 → ZMod 2 → ℝ≥0∞) : ℝ :=
  (M 0 0).toReal * (M 1 1).toReal - (M 0 1).toReal * (M 1 0).toReal

/-- The product of two 2×2 matrices. -/
noncomputable def mul2 (M N : ZMod 2 → ZMod 2 → ℝ≥0∞) (a b : ZMod 2) : ℝ≥0∞ :=
  M a 0 * N 0 b + M a 1 * N 1 b

/-- **The determinant is multiplicative.** -/
theorem det2_mul (M N : ZMod 2 → ZMod 2 → ℝ≥0∞) (hM : ∀ a b, M a b ≠ ⊤)
    (hN : ∀ a b, N a b ≠ ⊤) : det2 (mul2 M N) = det2 M * det2 N := by
  have h : ∀ a b, (mul2 M N a b).toReal =
      (M a 0).toReal * (N 0 b).toReal + (M a 1).toReal * (N 1 b).toReal := fun a b => by
    unfold mul2
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (hM a 0) (hN 0 b))
      (ENNReal.mul_ne_top (hM a 1) (hN 1 b)), ENNReal.toReal_mul, ENNReal.toReal_mul]
  unfold det2
  rw [h, h, h, h]
  ring

/-- Entries of a product of finite matrices are finite. -/
lemma mul2_ne_top (M N : ZMod 2 → ZMod 2 → ℝ≥0∞) (hM : ∀ a b, M a b ≠ ⊤)
    (hN : ∀ a b, N a b ≠ ⊤) (a b : ZMod 2) : mul2 M N a b ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (hM a 0) (hN 0 b),
    ENNReal.mul_ne_top (hM a 1) (hN 1 b)⟩

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Splitting two sums with a common first bit by the value of that bit. -/
lemma ind_split (a r l c c' : ZMod 2) :
    (if a + r = c then (1 : ℝ≥0∞) else 0) * (if a + l = c' then 1 else 0) =
      ∑ x : ZMod 2, (if a = x then 1 else 0) *
        ((if r = c + x then 1 else 0) * (if l = c' + x then 1 else 0)) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rw [ZMod2.univ_eq, Finset.sum_pair (by decide)]
  rcases ZMod2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases ZMod2.eq_zero_or_eq_one r with rfl | rfl <;>
    rcases ZMod2.eq_zero_or_eq_one l with rfl | rfl <;>
    rcases ZMod2.eq_zero_or_eq_one c with rfl | rfl <;>
    rcases ZMod2.eq_zero_or_eq_one c' with rfl | rfl <;>
    simp only [h01, h01.symm, h11, zero_add, add_zero, if_true, if_false, mul_one, mul_zero]

/-- **The trek.** The joint weight of `η s + Σ_R η` and `η s + Σ_L η`, for a source `s`
outside the disjoint sets `R` and `L`. -/
theorem trek_sum (q : I → PMF (ZMod 2)) (s : I) (R L : Finset I) (hsR : s ∉ R) (hsL : s ∉ L)
    (hRL : Disjoint R L) (c c' : ZMod 2) :
    ∑ η, prodW q η * ((if η s + ∑ e ∈ R, η e = c then 1 else 0) *
        (if η s + ∑ e ∈ L, η e = c' then 1 else 0)) =
      q s 0 * (psum q R c * psum q L c') + q s 1 * (psum q R (c + 1) * psum q L (c' + 1)) := by
  have hdep : ∀ x y : ZMod 2, DepOn (R ∪ L) (fun η =>
      (if ∑ e ∈ R, η e = x then 1 else 0) * (if ∑ e ∈ L, η e = y then 1 else 0)) :=
    fun x y η η' h => by
      simp only
      rw [Finset.sum_congr rfl (fun i hi => h i (Finset.mem_union_left L hi)),
        Finset.sum_congr rfl (fun i hi => h i (Finset.mem_union_right R hi))]
  have hsRL : s ∉ R ∪ L := fun h => (Finset.mem_union.mp h).elim hsR hsL
  have hpt : ∀ η : I → ZMod 2,
      (if η s + ∑ e ∈ R, η e = c then (1 : ℝ≥0∞) else 0) *
        (if η s + ∑ e ∈ L, η e = c' then 1 else 0) =
      ∑ x : ZMod 2, (if η s = x then 1 else 0) *
        ((if ∑ e ∈ R, η e = c + x then 1 else 0) * (if ∑ e ∈ L, η e = c' + x then 1 else 0)) := by
    intro η
    exact ind_split _ _ _ _ _
  have hind : ∀ x y : ZMod 2, ∑ η, prodW q η * ((if ∑ e ∈ R, η e = x then 1 else 0) *
      (if ∑ e ∈ L, η e = y then 1 else 0)) = psum q R x * psum q L y := by
    intro x y
    refine sum_prodW_mul q R _ _ (fun η η' h => by
      rw [Finset.sum_congr rfl (fun i hi => h i hi)]) (fun η η' h => ?_)
    rw [Finset.sum_congr rfl (fun i hi => h i (Finset.mem_compl.mpr
      (Finset.disjoint_right.mp hRL hi)))]
  simp_rw [hpt, Finset.mul_sum]
  rw [Finset.sum_comm, ZMod2.univ_eq, Finset.sum_pair (by decide),
    sum_prodW_coord_mul q hsRL 0 _ (hdep _ _), sum_prodW_coord_mul q hsRL 1 _ (hdep _ _),
    hind, hind, add_zero, add_zero]

/-- **The determinant of a trek** is `q s 0 · q s 1 · (R₀² − R₁²) · (L₀² − L₁²)`; it is
not `0` when `q s` is positive and both sums are biased. -/
theorem det2_trek (q : I → PMF (ZMod 2)) (s : I) (R L : Finset I) (hs0 : q s 0 ≠ 0)
    (hs1 : q s 1 ≠ 0) (hR : bias (psum q R) ≠ 0) (hL : bias (psum q L) ≠ 0) :
    det2 (fun c c' => q s 0 * (psum q R c * psum q L c') +
      q s 1 * (psum q R (c + 1) * psum q L (c' + 1))) ≠ 0 := by
  have ht : ∀ c c' : ZMod 2, (q s 0 * (psum q R c * psum q L c') +
      q s 1 * (psum q R (c + 1) * psum q L (c' + 1))).toReal =
      (q s 0).toReal * ((psum q R c).toReal * (psum q L c').toReal) +
        (q s 1).toReal * ((psum q R (c + 1)).toReal * (psum q L (c' + 1)).toReal) := by
    intro c c'
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ((q s).apply_ne_top 0)
        (ENNReal.mul_ne_top (psum_ne_top q R c) (psum_ne_top q L c')))
        (ENNReal.mul_ne_top ((q s).apply_ne_top 1)
          (ENNReal.mul_ne_top (psum_ne_top q R _) (psum_ne_top q L _))),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hR1 : (psum q R 0).toReal + (psum q R 1).toReal = 1 := by
    rw [← ENNReal.toReal_add (psum_ne_top q R 0) (psum_ne_top q R 1), psum_add]
    rfl
  have hL1 : (psum q L 0).toReal + (psum q L 1).toReal = 1 := by
    rw [← ENNReal.toReal_add (psum_ne_top q L 0) (psum_ne_top q L 1), psum_add]
    rfl
  unfold det2
  beta_reduce
  rw [ht 0 0, ht 0 1, ht 1 0, ht 1 1]
  simp only [show (1 : ZMod 2) + 1 = 0 from rfl, zero_add]
  have e : ∀ q0 q1 R0 R1 L0 L1 : ℝ,
      (q0 * (R0 * L0) + q1 * (R1 * L1)) * (q0 * (R1 * L1) + q1 * (R0 * L0)) -
        (q0 * (R0 * L1) + q1 * (R1 * L0)) * (q0 * (R1 * L0) + q1 * (R0 * L1)) =
      q0 * q1 * ((R0 - R1) * (R0 + R1)) * ((L0 - L1) * (L0 + L1)) := by
    intros
    ring
  rw [e, hR1, hL1, mul_one, mul_one]
  have hq0 : (q s 0).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hs0, (q s).apply_ne_top 0⟩
  have hq1 : (q s 1).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hs1, (q s).apply_ne_top 1⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hq0 hq1) hR) hL

end det2

/-! ## Bit networks on a DAG -/

section bitnet

variable {V : Type*} [DecidableEq V] [Fintype V] {K : Type*} [Fintype K] [DecidableEq K]

/-- **A bit network on `G`.** The value of a node is a vector `K → ZMod 2`. The bit
`(v, c)` is the sum of its input bits `inp v c`, which are bits of parents of `v`, plus an
independent noise with law `law v c`. -/
structure BitSpec (G : DAG V) (K : Type*) where
  inp : V → K → Finset (V × K)
  law : V → K → PMF (ZMod 2)
  edge : ∀ v c, ∀ e ∈ inp v c, G.edge e.1 v

variable {G : DAG V}

/-- The input of the bit `(v, c)`, read from the values of the parents. -/
def inS (S : BitSpec G K) (v : V) (pa : ∀ _ : {u // u ∈ G.parents v}, K → ZMod 2) (c : K) :
    ZMod 2 :=
  ∑ e ∈ S.inp v c, (if h : e.1 ∈ G.parents v then pa ⟨e.1, h⟩ e.2 else 0)

/-- A shifted law on `ZMod 2` still sums to `1`. -/
lemma sum_shift (p : PMF (ZMod 2)) (a : ZMod 2) : ∑ x, p (x + a) = 1 := by
  rw [← sum_pmf p]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun x => rfl)

/-- A product of laws, one per coordinate, sums to `1`. -/
lemma sum_prod_laws (f : K → ZMod 2 → ℝ≥0∞) (hf : ∀ c, ∑ x, f c x = 1) :
    ∑ z : K → ZMod 2, ∏ c, f c (z c) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun c _ => hf c

/-- The kernel of a bit network at `v`: independent bits, each its input plus noise. -/
noncomputable def kernB (S : BitSpec G K) (v : V)
    (pa : ∀ _ : {u // u ∈ G.parents v}, K → ZMod 2) : PMF (K → ZMod 2) :=
  PMF.ofFintype (fun z => ∏ c, S.law v c (z c + inS S v pa c))
    (sum_prod_laws _ (fun _ => sum_shift _ _))

/-- **The causal model of a bit network.** -/
noncomputable def BN (S : BitSpec G K) : G.CausalModel (fun _ => K → ZMod 2) where
  fin := fun _ => inferInstance
  deq := fun _ => inferInstance
  kernel := kernB S

/-- **The noise map**: an assignment to its noise terms, bit by bit. -/
def nmap (S : BitSpec G K)
    (p : Assignment (α := fun _ : V => K → ZMod 2) (Finset.univ : Finset V)) : V × K → ZMod 2 :=
  fun e => p ⟨e.1, Finset.mem_univ _⟩ e.2 + ∑ e' ∈ S.inp e.1 e.2, p ⟨e'.1, Finset.mem_univ _⟩ e'.2

/-- The kernel factor of a bit network at a full assignment. -/
lemma kfac_BN (S : BitSpec G K)
    (p : Assignment (α := fun _ : V => K → ZMod 2) (Finset.univ : Finset V)) (v : V) :
    kfac (BN S) Finset.univ p v = ∏ c, S.law v c (nmap S p (v, c)) := by
  rw [kfac_univ]
  show kernB S v _ _ = _
  unfold kernB
  rw [PMF.ofFintype_apply]
  refine Finset.prod_congr rfl fun c _ => ?_
  unfold nmap inS
  congr 2
  refine Finset.sum_congr rfl fun e he => ?_
  rw [dif_pos (DAG.mem_parents.mpr (S.edge v c e he))]
  rfl

/-- **The joint weight of a bit network** is the product weight of its noise terms. -/
theorem joint_BN (S : BitSpec G K)
    (p : Assignment (α := fun _ : V => K → ZMod 2) (Finset.univ : Finset V)) :
    (BN S).fullJoint p = prodW (fun e => S.law e.1 e.2) (nmap S p) := by
  rw [fullJoint_apply_prod, prodW, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun v _ => kfac_BN S p v

/-- Full assignments of vectors are functions on `V × K`. -/
def flatE : Assignment (α := fun _ : V => K → ZMod 2) (Finset.univ : Finset V) ≃
    (V × K → ZMod 2) where
  toFun p x := p ⟨x.1, Finset.mem_univ _⟩ x.2
  invFun η v c := η (v.1, c)
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq K] in
/-- **The noise map is injective**: the inputs of a bit come from parents, of smaller
rank. -/
theorem nmap_injective (S : BitSpec G K) : Function.Injective (nmap S) := by
  intro p p' h
  have key : ∀ n, ∀ v : V, G.rank v < n → p ⟨v, Finset.mem_univ v⟩ = p' ⟨v, Finset.mem_univ v⟩ := by
    intro n
    induction n with
    | zero => intro v hv; omega
    | succ n ih =>
      intro v hv
      funext c
      have e := congrFun h (v, c)
      unfold nmap at e
      have hs : ∑ e' ∈ S.inp v c, p ⟨e'.1, Finset.mem_univ _⟩ e'.2 =
          ∑ e' ∈ S.inp v c, p' ⟨e'.1, Finset.mem_univ _⟩ e'.2 :=
        Finset.sum_congr rfl fun e' he' => by
          rw [ih e'.1 (lt_of_lt_of_le (G.rank_strict_mono _ _ (S.edge v c e' he'))
            (Nat.lt_succ_iff.mp hv))]
      rw [hs] at e
      exact add_right_cancel e
  funext v
  exact key (G.rank v.1 + 1) v.1 (Nat.lt_succ_self _)

omit [DecidableEq K] in
/-- **The noise map is a bijection.** -/
theorem nmap_bijective (S : BitSpec G K) : Function.Bijective (nmap S) := by
  have h : nmap S = (nmap S ∘ (flatE (V := V) (K := K)).symm) ∘ flatE := by
    funext p
    simp
  rw [h]
  refine Function.Bijective.comp ?_ (flatE (V := V) (K := K)).bijective
  refine Finite.injective_iff_bijective.mp ?_
  exact (nmap_injective S).comp (flatE (V := V) (K := K)).symm.injective

/-- **Sums over assignments become sums over noise terms.** -/
theorem tsum_nmap (S : BitSpec G K) (H : (V × K → ZMod 2) → ℝ≥0∞) :
    ∑' p : Assignment (α := fun _ : V => K → ZMod 2) (Finset.univ : Finset V), H (nmap S p) =
      ∑ η, H η := by
  rw [← tsum_fintype (L := SummationFilter.unconditional _)]
  exact (Equiv.ofBijective _ (nmap_bijective S)).tsum_eq H

/-- The laws of the noise terms under `do(x)`: point masses at `x` on `X`. -/
noncomputable def lawDo (S : BitSpec G K) (X : Finset V)
    (x : Assignment (α := fun _ : V => K → ZMod 2) X) (e : V × K) : PMF (ZMod 2) :=
  if h : e.1 ∈ X then PMF.pure (x ⟨e.1, h⟩ e.2) else S.law e.1 e.2

/-- **The joint weight under `do(x)`**, when no bit of `X` has inputs: the product weight of
the noise terms, with point masses on `X`. -/
theorem joint_do_BN (S : BitSpec G K) (X : Finset V)
    (x : Assignment (α := fun _ : V => K → ZMod 2) X) (hX : ∀ v ∈ X, ∀ c, S.inp v c = ∅)
    (p : Assignment (α := fun _ : V => K → ZMod 2) (Finset.univ : Finset V)) :
    (doModel (BN S) X x).fullJoint p = prodW (lawDo S X x) (nmap S p) := by
  rw [fullJoint_apply_prod, prodW, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [kfac_doModel]
  by_cases hv : v ∈ X
  · rw [dif_pos hv]
    have hn : ∀ c, nmap S p (v, c) = p ⟨v, Finset.mem_univ v⟩ c := fun c => by
      unfold nmap
      rw [hX v hv c, Finset.sum_empty, add_zero]
    simp only [lawDo, dif_pos hv, hn, PMF.pure_apply]
    by_cases he : p ⟨v, Finset.mem_univ v⟩ = x ⟨v, hv⟩
    · rw [if_pos he]
      exact (Finset.prod_eq_one fun c _ => by rw [if_pos (congrFun he c)]).symm
    · rw [if_neg he]
      obtain ⟨c, hc⟩ : ∃ c, p ⟨v, Finset.mem_univ v⟩ c ≠ x ⟨v, hv⟩ c := by
        by_contra hne
        exact he (funext fun c => by
          by_contra hc
          exact hne ⟨c, hc⟩)
      exact (Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)).symm
  · rw [dif_neg hv, kfac_BN]
    simp only [lawDo, dif_neg hv]

end bitnet

end Idc
