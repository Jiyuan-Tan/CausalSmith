/-
Copyright (c) 2026 Johan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan, Claude
-/

module

public import Causalean.SCM.ID.DiscreteID.Completeness.DoLatentSum
public import Causalean.SCM.ID.DiscreteID.Completeness.RespObs

/-! # Interventional transfer for the response-function model

The response model `respSCM` of a PearlDoCalculus model `M` (built in `RespModel`) has the same
interventional laws as `M`: for an intervention on observed variables and an outcome set of
observed nodes, the post-intervention probability of outcome values (`doKernelY`) equals `M`'s
probability of their first components under `do` of the first components of the intervention
values (`respSCM_doKernelY_singleton`).

**How.** Both sides are written as the same finite sum over values of the observed variables
that agree with the intervention and outcome values, of the latent sum of kernel products off the
intervention set.

* On the Causalean side (`respSCM_doKernelY_singleton_eq_sum`), the post-intervention law is a
  sum over observed assignments of the latent probability that the structural equations off the
  intervention set hold (`doKernelY_singleton_eq_sum`). Observed assignments of the response
  model are values of the observed variables (`obsValEquiv`). The latent sum is computed as in
  `RespObs`, except that the response functions of intervened variables are unconstrained and
  sum out to one (`respSCM_latentSum_off`, `sum_response_imp`).
* On the PearlDoCalculus side (`doModel_marginal_eq_sum_lat`), the intervened model has the same
  marginals as the pinned model on the same graph, whose kernels on the intervention set are
  point masses (`pinModel`, `doModel_marginal_eq_pinModel`). Its marginal on the outcome set is a
  sum of its marginal on the observed vertices (`marginal_eq_sum_marginal`), which
  `marginal_obs_eq_sum_lat` computes; the point masses become the agreement with the
  intervention values.

## Main results

* `pinModel`, `doModel_marginal_eq_pinModel`, `marginal_eq_sum_marginal`
* `respSCM_latentSum_off`
* `respSCM_doKernelY_singleton_eq_sum`, `doModel_marginal_eq_sum_lat`
* `respSCM_doKernelY_singleton`
-/

@[expose] public section

noncomputable section

open Causalean.Graph Causalean.Mathlib.MeasureTheory

namespace Causalean.SCM.ID.Completeness

open scoped ENNReal BigOperators

universe u v

/-- **Summing out a response function that may be unconstrained.** For [finite types of inputs
and outputs](hyp:P,A), [weights on outputs for each input, summing to one for every
input](hyp:g,hg), [an input](hyp:p₀), [an output](hyp:a) and [a condition](hyp:c), [the sum,
over all functions from inputs to outputs that send the given input to the given output when the
condition holds, of the product over inputs of the weight of the function's output is the weight
of the given output at the given input when the condition holds, and one otherwise](goal). -/
theorem sum_response_imp {P A : Type*} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
    (g : P → A → ℝ≥0∞) (hg : ∀ p, ∑ b, g p b = 1) (p₀ : P) (a : A) (c : Prop) [Decidable c] :
    ∑ f : P → A, (if (c → f p₀ = a) then ∏ p, g p (f p) else 0) =
      if c then g p₀ a else 1 := by
  by_cases hc : c
  · simp only [hc, true_implies, if_true]
    exact sum_response g hg p₀ a
  · simp only [hc, false_implies, if_true, if_false]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun p _ => hg p

section Pin

variable {V : Type*} [DecidableEq V] [Fintype V] {D : PearlDoCalculus.DAG V}
variable {β : V → Type*}

/-- For [a PearlDoCalculus model](hyp:M), [a vertex set](hyp:X) and [values on it](hyp:x), [the
pinned model](goal) is the model on the same graph whose kernel at a vertex of the set is the
point mass at its value, whatever its parents, and is unchanged elsewhere. -/
def pinModel (M : D.CausalModel β) (X : Finset V)
    (x : PearlDoCalculus.DAG.CausalModel.Assignment (α := β) X) : D.CausalModel β where
  fin := M.fin
  deq := M.deq
  kernel w p := if hw : w ∈ X then PMF.pure (x ⟨w, hw⟩) else M.kernel w p

/-- [The kernel of the pinned model](hyp:M,X,x) [is the point mass at the pinned value on the
set and the original kernel elsewhere](goal). -/
theorem pinModel_kernel (M : D.CausalModel β) (X : Finset V)
    (x : PearlDoCalculus.DAG.CausalModel.Assignment (α := β) X) (w : V)
    (p : ∀ u : {u // u ∈ D.parents w}, β u.1) :
    (pinModel M X x).kernel w p =
      if hw : w ∈ X then PMF.pure (x ⟨w, hw⟩) else M.kernel w p :=
  rfl

open Classical in
/-- For [a PearlDoCalculus model](hyp:M), [a vertex set with values on it](hyp:X,x), [a full
assignment](hyp:u) and [a vertex](hyp:w), [the kernel factor of the pinned model at the vertex
is the indicator that the assignment takes the pinned value, on the set, and the original
factor elsewhere](goal). -/
theorem kfac_pinModel (M : D.CausalModel β) (X : Finset V)
    (x : PearlDoCalculus.DAG.CausalModel.Assignment (α := β) X)
    (u : PearlDoCalculus.DAG.CausalModel.Assignment (α := β) (Finset.univ : Finset V)) (w : V) :
    PearlDoCalculus.kfac (pinModel M X x) Finset.univ u w =
      if hw : w ∈ X then (if u ⟨w, Finset.mem_univ w⟩ = x ⟨w, hw⟩ then 1 else 0)
      else PearlDoCalculus.kfac M Finset.univ u w := by
  have hc : w ∈ (Finset.univ : Finset V) ∧ D.parents w ⊆ Finset.univ :=
    ⟨Finset.mem_univ w, Finset.subset_univ _⟩
  unfold PearlDoCalculus.kfac
  simp only [dif_pos hc]
  rw [pinModel_kernel]
  by_cases hw : w ∈ X
  · rw [dif_pos hw, dif_pos hw, PMF.pure_apply]
  · rw [dif_neg hw, dif_neg hw]

/-- **The intervention as a pinned model.** For [a PearlDoCalculus model](hyp:M), [an
intervention set with values](hyp:X,x) and [a vertex set](hyp:S), [the marginal of the
intervened model on the set equals the marginal of the pinned model](goal). -/
theorem doModel_marginal_eq_pinModel (M : D.CausalModel β) (X : Finset V)
    (x : PearlDoCalculus.DAG.CausalModel.Assignment (α := β) X) (S : Finset V) :
    (DoCalculus.doModel M X x).marginal S = (pinModel M X x).marginal S := by
  let _ : ∀ w, Fintype (β w) := M.fin
  ext a
  rw [marginal_apply_eq_sum, marginal_apply_eq_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [DoCalculus.kfac_doModel, kfac_pinModel]

omit [DecidableEq V] [Fintype V] in
/-- An assignment restricts to a given assignment of a subset exactly when the two agree at
every vertex of the subset. -/
theorem restrict_eq_iff' {S T : Finset V} (h : S ⊆ T)
    (b : PearlDoCalculus.DAG.CausalModel.Assignment (α := β) T)
    (a : PearlDoCalculus.DAG.CausalModel.Assignment (α := β) S) :
    b.restrict h = a ↔ ∀ w (hw : w ∈ S), b ⟨w, h hw⟩ = a ⟨w, hw⟩ := by
  constructor
  · intro hb w hw
    exact congrFun hb ⟨w, hw⟩
  · intro hb
    funext w
    exact hb w.1 w.2

open Classical in
/-- **A marginal of a marginal.** For [a PearlDoCalculus model with finite value
types](hyp:M), [a vertex set inside a larger one](hyp:hST) and [an assignment of the smaller
set](hyp:a), [the marginal probability of the assignment is the sum, over the assignments of
the larger set that restrict to it, of their marginal probabilities](goal). -/
theorem marginal_eq_sum_marginal [∀ w, Fintype (β w)] (M : D.CausalModel β) {S T : Finset V}
    (hST : S ⊆ T) (a : PearlDoCalculus.DAG.CausalModel.Assignment (α := β) S) :
    M.marginal S a =
      ∑ b : PearlDoCalculus.DAG.CausalModel.Assignment (α := β) T,
        if b.restrict hST = a then M.marginal T b else 0 := by
  have hmap : M.marginal S =
      (M.marginal T).map (PearlDoCalculus.DAG.CausalModel.Assignment.restrict hST) := by
    unfold PearlDoCalculus.DAG.CausalModel.marginal
    rw [PMF.map_comp]
    rfl
  rw [hmap, PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b.restrict hST = a
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

end Pin

variable {N : Type u} [DecidableEq N] [Fintype N]

section Transfer

variable (G : SWIGGraph N) (hlat : ∀ w ∈ G.observed, ∃ ℓ ∈ G.unobserved, G.dag.edge ℓ w)
variable {α : N → Type v}

/-- For [values of the observed variables](hyp:a), [an assignment of the observed nodes of the
response model](goal) with those first components and trivial response parts. -/
def obsLift (a : ∀ n : ObsIdx G, α n.1) : ValuesOn G.observed (swigΩ (RespΩ G hlat α))
  | ⟨SWIGNode.random n, h⟩ => (respEquiv G hlat n).symm (a ⟨n, h⟩, respFnsObs G hlat h)
  | ⟨SWIGNode.fixed _, h⟩ =>
    False.elim (by obtain ⟨k, hk⟩ := G.observed_is_random _ h; cases hk)

/-- [The lifted observed assignment](hyp:a) [takes a given value at an observed node exactly when
that value's first component is the variable's value](goal). -/
theorem obsLift_eq_iff (a : ∀ n : ObsIdx G, α n.1) {n : N}
    (h : SWIGNode.random n ∈ G.observed) (ω : RespΩ G hlat α n) :
    obsLift G hlat a ⟨SWIGNode.random n, h⟩ = ω ↔ a ⟨n, h⟩ = rfst G hlat ω := by
  have hsub := subsingleton_respFns G hlat (α := α) h
  change (respEquiv G hlat n).symm (a ⟨n, h⟩, respFnsObs G hlat h) = ω ↔ _
  rw [Equiv.symm_apply_eq, Prod.ext_iff, and_iff_left (Subsingleton.elim _ _)]
  rfl

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat),
[the assignments of the observed nodes of the response model correspond one to one with values of
the observed variables](goal), by taking first components. -/
def obsValEquiv : ValuesOn G.observed (swigΩ (RespΩ G hlat α)) ≃ (∀ n : ObsIdx G, α n.1) where
  toFun := xFst G hlat
  invFun := obsLift G hlat
  left_inv x := by
    funext ⟨w, hw⟩
    obtain ⟨n, rfl⟩ := G.observed_is_random w hw
    exact (obsLift_eq_iff G hlat _ hw _).mpr rfl
  right_inv _ := rfl

/-- For [the values of the random copies of an intervention set](hyp:t), [the intervention
values](goal) of the PearlDoCalculus model: their first components. -/
def tFst {X : Finset N} (t : ValuesOn (X.image SWIGNode.random) (swigΩ (RespΩ G hlat α))) :
    PearlDoCalculus.DAG.CausalModel.Assignment (α := α) X :=
  fun d => rfst G hlat (t ⟨SWIGNode.random d.1, Finset.mem_image_of_mem _ d.2⟩)

/-- For [values of a set of nodes](hyp:y), [the values of its random index set](goal) in the
PearlDoCalculus model: their first components. -/
def yFst {Y : Finset (SWIGNode N)} (y : ValuesOn Y (swigΩ (RespΩ G hlat α))) :
    PearlDoCalculus.DAG.CausalModel.Assignment (α := α) (SWIGNode.randomIndex Y) :=
  fun n => rfst G hlat (y ⟨SWIGNode.random n.1, SWIGNode.mem_randomIndex.mp n.2⟩)

/-- For [a SWIG graph](hyp:G), [values of the observed variables correspond one to one with
assignments of the observed vertices of the translated graph](goal). -/
def toPearlObsEquiv :
    (∀ n : ObsIdx G, α n.1) ≃
      PearlDoCalculus.DAG.CausalModel.Assignment (α := α) G.pearlLatentsᶜ where
  toFun := toPearlObs G
  invFun b n := b ⟨n.1, Finset.mem_compl.mpr ((G.mem_pearlLatents).not.mpr (not_not.mpr n.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- [The correspondence with assignments of the observed vertices](hyp:G) [is
`toPearlObs`](goal). -/
@[simp] theorem toPearlObsEquiv_apply (a : ∀ n : ObsIdx G, α n.1) :
    toPearlObsEquiv G a = toPearlObs G a :=
  rfl

variable [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)]

/-- **The latent sum for local consistency off an intervention set.** For [the response
model](hyp:G,hlat,hG,M), [a fixed-value assignment](hyp:s), [a set of variables](hyp:X) and [an
assignment of the observed nodes](hyp:x), [the latent probability that every structural equation
outside the random copies of the set holds is the sum, over values of the latent variables, of
the product of the model's latent probabilities and, over observed variables outside the set, the
model's probability of the observed value given the parent values](goal). -/
theorem respSCM_latentSum_off (hG : G.isStandard) (M : G.toPearlDAG.CausalModel α)
    (s : ValuesOn G.fixed (swigΩ (RespΩ G hlat α))) (X : Finset N)
    (x : ValuesOn G.observed (swigΩ (RespΩ G hlat α))) :
    (respSCM G hlat hG M).latentProduct {ℓ | ∀ v (hv : v ∈ G.observed),
        v ∉ X.image SWIGNode.random → (respSCM G hlat hG M).localConsistent s x v hv ℓ} =
      ∑ uL : (∀ m : LatIdx G, α m.1),
        (∏ m, M.kernel m.1 (latentNoParents G m.2) (uL m)) *
          ∏ n : ObsIdx G, (if n.1 ∉ X then
            M.kernel n.1 (paOf G (xFst G hlat x) uL n.1) (xFst G hlat x n) else 1) := by
  classical
  set a := xFst G hlat x with ha
  refine (latentProduct_eq_sum _ _).trans ?_
  refine ((latOfEquiv G hlat).sum_comp _).symm.trans ?_
  refine (Fintype.sum_prod_type _).trans ?_
  refine Finset.sum_congr rfl fun uL _ => ?_
  set Φ : ∀ m : LatIdx G, RespFns G hlat α m.1 → ℝ≥0∞ := fun m ρ =>
    M.kernel m.1 (latentNoParents G m.2) (uL m) *
      ∏ w : Grp G hlat m,
        ((if (w.1 ∉ X → ρ w (paOf G a uL w.1) = a ⟨w.1, w.2.1⟩) then 1 else 0) *
          ∏ p, M.kernel w.1 p (ρ w p)) with hΦ
  have hind : ∀ r : ∀ m : LatIdx G, RespFns G hlat α m.1,
      (∏ m : LatIdx G, ∏ w : Grp G hlat m,
        (if (w.1 ∉ X → r m w (paOf G a uL w.1) = a ⟨w.1, w.2.1⟩) then (1 : ℝ≥0∞) else 0)) =
        if ∀ n : ObsIdx G, n.1 ∉ X →
          r (latParIdx G hlat n) ⟨n.1, n.2, rfl⟩ (paOf G a uL n.1) = a n
        then 1 else 0 := by
    intro r
    rw [← prod_obs_eq_prod_lat G hlat (fun m w =>
      if (w.1 ∉ X → r m w (paOf G a uL w.1) = a ⟨w.1, w.2.1⟩) then (1 : ℝ≥0∞) else 0)]
    exact Fintype.prod_boole
  have hmemX : ∀ n : N, SWIGNode.random n ∈ X.image SWIGNode.random → n ∈ X := by
    intro n hn
    obtain ⟨d, hd, hdn⟩ := Finset.mem_image.mp hn
    injection hdn with h
    exact h ▸ hd
  refine Eq.trans (b := ∑ r : (∀ m : LatIdx G, RespFns G hlat α m.1), ∏ m, Φ m (r m))
    (Finset.sum_congr rfl fun r _ => ?_) ?_
  · rw [latOfEquiv_apply, respSCM_latentWeight]
    have hprod : ∏ m, Φ m (r m) =
        (∏ m : LatIdx G, ∏ w : Grp G hlat m,
          (if (w.1 ∉ X → r m w (paOf G a uL w.1) = a ⟨w.1, w.2.1⟩) then (1 : ℝ≥0∞) else 0)) *
        ∏ m : LatIdx G, respWeightPair G hlat M m.2 (uL m) (r m) := by
      simp only [hΦ, respWeightPair, Finset.prod_mul_distrib]
      ring
    rw [hprod, hind]
    by_cases hc : ∀ n : ObsIdx G, n.1 ∉ X →
        r (latParIdx G hlat n) ⟨n.1, n.2, rfl⟩ (paOf G a uL n.1) = a n
    · rw [if_pos hc, one_mul]
      refine if_pos fun v hv hvX => ?_
      obtain ⟨k, rfl⟩ := G.observed_is_random v hv
      exact (respSCM_localConsistent_iff G hlat hG M s x uL r ⟨k, hv⟩).mpr
        (hc ⟨k, hv⟩ fun hk => hvX (Finset.mem_image_of_mem _ hk))
    · rw [if_neg hc, zero_mul]
      refine if_neg fun h => hc fun n hnX => ?_
      exact (respSCM_localConsistent_iff G hlat hG M s x uL r n).mp
        (h _ n.2 fun hm => hnX (hmemX n.1 hm))
  · refine (Fintype.prod_sum Φ).symm.trans ?_
    have hΦsum : ∀ m : LatIdx G, ∑ ρ, Φ m ρ =
        M.kernel m.1 (latentNoParents G m.2) (uL m) *
          ∏ w : Grp G hlat m, (if w.1 ∉ X then
            M.kernel w.1 (paOf G a uL w.1) (a ⟨w.1, w.2.1⟩) else 1) := by
      intro m
      simp only [hΦ]
      have hps := Fintype.prod_sum (fun (w : Grp G hlat m) (f : PVals G α w.1 → α w.1) =>
        (if (w.1 ∉ X → f (paOf G a uL w.1) = a ⟨w.1, w.2.1⟩) then (1 : ℝ≥0∞) else 0) *
          ∏ p, M.kernel w.1 p (f p))
      beta_reduce at hps
      rw [← Finset.mul_sum, ← hps]
      congr 1
      refine Finset.prod_congr rfl fun w _ => ?_
      simp only [boole_mul]
      exact sum_response_imp (fun p b => M.kernel w.1 p b) (fun p => pmf_sum_eq_one _) _ _ _
    rw [Finset.prod_congr rfl fun m _ => hΦsum m, Finset.prod_mul_distrib,
      ← prod_obs_eq_prod_lat G hlat (fun m w => if w.1 ∉ X then
        M.kernel w.1 (paOf G a uL w.1) (a ⟨w.1, w.2.1⟩) else 1)]

/-- **The interventional law of the response model as a sum.** For [the response
model](hyp:G,hlat,hG,M), [an intervention on observed variables](hyp:X,hObs,hFix), [an outcome
set of observed nodes disjoint from it](hyp:Y,hY,hYX), [fixed values](hyp:s0), [intervention
values](hyp:t) and [outcome values](hyp:y), [the post-intervention probability of the outcome
values is the sum, over values of the observed variables that take the intervention values on the
intervention set and the outcome values on the outcome set, of the latent sum of the kernel
products off the intervention set](goal). -/
theorem respSCM_doKernelY_singleton_eq_sum (hG : G.isStandard) (M : G.toPearlDAG.CausalModel α)
    (X : Finset N) (hObs : ∀ D ∈ X, SWIGNode.random D ∈ G.observed)
    (hFix : ∀ D ∈ X, SWIGNode.fixed D ∉ G.fixed)
    (Y : Finset (SWIGNode N)) (hY : Y ⊆ G.observed) (hYX : ∀ D ∈ X, SWIGNode.random D ∉ Y)
    (s0 : ValuesOn G.fixed (swigΩ (RespΩ G hlat α)))
    (t : ValuesOn (X.image SWIGNode.random) (swigΩ (RespΩ G hlat α)))
    (y : ValuesOn Y (swigΩ (RespΩ G hlat α))) :
    (respSCM G hlat hG M).doKernelY X hObs hFix Y hY s0 t {y} =
      ∑ a : (∀ n : ObsIdx G, α n.1),
        if (∀ d (hd : d ∈ X), a ⟨d, hObs d hd⟩ = tFst G hlat t ⟨d, hd⟩) ∧
            (∀ n (hn : n ∈ SWIGNode.randomIndex Y),
              a ⟨n, hY (SWIGNode.mem_randomIndex.mp hn)⟩ = yFst G hlat y ⟨n, hn⟩) then
          ∑ uL : (∀ m : LatIdx G, α m.1),
            (∏ m, M.kernel m.1 (latentNoParents G m.2) (uL m)) *
              ∏ n : ObsIdx G, (if n.1 ∉ X then
                M.kernel n.1 (paOf G a uL n.1) (a n) else 1)
        else 0 := by
  classical
  refine (doKernelY_singleton_eq_sum (respSCM G hlat hG M) X hObs hFix Y hY hYX s0 t y).trans ?_
  refine ((obsValEquiv G hlat).symm.sum_comp _).symm.trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : (∀ d (hd : d ∈ X), a ⟨d, hObs d hd⟩ = tFst G hlat t ⟨d, hd⟩) ∧
      (∀ n (hn : n ∈ SWIGNode.randomIndex Y),
        a ⟨n, hY (SWIGNode.mem_randomIndex.mp hn)⟩ = yFst G hlat y ⟨n, hn⟩)
  · rw [if_pos h]
    refine (if_pos ⟨fun v hvo hv => ?_, fun v hv => ?_⟩).trans
      (respSCM_latentSum_off G hlat hG M s0 X (obsLift G hlat a))
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
      exact (obsLift_eq_iff G hlat a hvo _).mpr (h.1 d hd)
    · obtain ⟨n, rfl⟩ := G.observed_is_random v (hY hv)
      exact (obsLift_eq_iff G hlat a (hY hv) _).mpr (h.2 n (SWIGNode.mem_randomIndex.mpr hv))
  · rw [if_neg h]
    refine if_neg fun hp => h ⟨fun d hd => ?_, fun n hn => ?_⟩
    · exact (obsLift_eq_iff G hlat a (hObs d hd) _).mp
        (hp.1 _ (hObs d hd) (Finset.mem_image_of_mem _ hd))
    · exact (obsLift_eq_iff G hlat a _ _).mp (hp.2 _ (SWIGNode.mem_randomIndex.mp hn))

/-- **The post-intervention marginal of a PearlDoCalculus model as a sum.** For [a
PearlDoCalculus model on the translated graph](hyp:M), [an intervention on observed
variables](hyp:X,hX) with [values](hyp:x'), [a set of observed variables](hyp:Y',hY') and
[values on it](hyp:a'), [the post-intervention probability of those values is the sum, over
values of the observed variables that take the intervention values on the intervention set and
the given values on the outcome set, of the latent sum of the kernel products off the
intervention set](goal). -/
theorem doModel_marginal_eq_sum_lat (M : G.toPearlDAG.CausalModel α) (X : Finset N)
    (hX : ∀ d ∈ X, SWIGNode.random d ∈ G.observed)
    (x' : PearlDoCalculus.DAG.CausalModel.Assignment (α := α) X) (Y' : Finset N)
    (hY' : ∀ n ∈ Y', SWIGNode.random n ∈ G.observed)
    (a' : PearlDoCalculus.DAG.CausalModel.Assignment (α := α) Y') :
    (DoCalculus.doModel M X x').marginal Y' a' =
      ∑ a : (∀ n : ObsIdx G, α n.1),
        if (∀ d (hd : d ∈ X), a ⟨d, hX d hd⟩ = x' ⟨d, hd⟩) ∧
            (∀ n (hn : n ∈ Y'), a ⟨n, hY' n hn⟩ = a' ⟨n, hn⟩) then
          ∑ uL : (∀ m : LatIdx G, α m.1),
            (∏ m, M.kernel m.1 (latentNoParents G m.2) (uL m)) *
              ∏ n : ObsIdx G, (if n.1 ∉ X then
                M.kernel n.1 (paOf G a uL n.1) (a n) else 1)
        else 0 := by
  classical
  have hY'O : Y' ⊆ G.pearlLatentsᶜ := fun n hn =>
    Finset.mem_compl.mpr ((G.mem_pearlLatents).not.mpr (not_not.mpr (hY' n hn)))
  rw [doModel_marginal_eq_pinModel, marginal_eq_sum_marginal _ hY'O,
    ← (toPearlObsEquiv G).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [toPearlObsEquiv_apply, marginal_obs_eq_sum_lat]
  have hk : ∀ m : LatIdx G, ∀ p, (pinModel M X x').kernel m.1 p = M.kernel m.1 p :=
    fun m p => dif_neg fun hm => not_observed_of_unobserved G m.2 (hX _ hm)
  have hprod : ∀ uL : (∀ m : LatIdx G, α m.1),
      ∏ n : ObsIdx G, (pinModel M X x').kernel n.1 (paOf G a uL n.1) (a n) =
        (if ∀ d (hd : d ∈ X), a ⟨d, hX d hd⟩ = x' ⟨d, hd⟩ then 1 else 0) *
          ∏ n : ObsIdx G, (if n.1 ∉ X then M.kernel n.1 (paOf G a uL n.1) (a n) else 1) := by
    intro uL
    by_cases hc : ∀ d (hd : d ∈ X), a ⟨d, hX d hd⟩ = x' ⟨d, hd⟩
    · rw [if_pos hc, one_mul]
      refine Finset.prod_congr rfl fun n _ => ?_
      rw [pinModel_kernel]
      by_cases hn : n.1 ∈ X
      · rw [dif_pos hn, if_neg (not_not.mpr hn), PMF.pure_apply, if_pos (hc n.1 hn)]
      · rw [dif_neg hn, if_pos hn]
    · rw [if_neg hc, zero_mul]
      push Not at hc
      obtain ⟨d, hd, hne⟩ := hc
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨d, hX d hd⟩) ?_
      rw [pinModel_kernel, dif_pos hd, PMF.pure_apply, if_neg hne]
  have hS : ∑ uL : (∀ m : LatIdx G, α m.1),
      (∏ m, (pinModel M X x').kernel m.1 (latentNoParents G m.2) (uL m)) *
        ∏ n : ObsIdx G, (pinModel M X x').kernel n.1 (paOf G a uL n.1) (a n) =
      (if ∀ d (hd : d ∈ X), a ⟨d, hX d hd⟩ = x' ⟨d, hd⟩ then 1 else 0) *
        ∑ uL : (∀ m : LatIdx G, α m.1),
          (∏ m, M.kernel m.1 (latentNoParents G m.2) (uL m)) *
            ∏ n : ObsIdx G, (if n.1 ∉ X then M.kernel n.1 (paOf G a uL n.1) (a n) else 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun uL _ => ?_
    rw [hprod uL, Finset.prod_congr rfl fun m _ => congrArg (fun q : PMF _ => q (uL m)) (hk m _)]
    ring
  rw [hS]
  have hCY : (toPearlObs G a).restrict hY'O = a' ↔
      ∀ n (hn : n ∈ Y'), a ⟨n, hY' n hn⟩ = a' ⟨n, hn⟩ :=
    restrict_eq_iff' hY'O _ _
  by_cases hy : ∀ n (hn : n ∈ Y'), a ⟨n, hY' n hn⟩ = a' ⟨n, hn⟩
  · rw [if_pos (hCY.mpr hy)]
    by_cases hx : ∀ d (hd : d ∈ X), a ⟨d, hX d hd⟩ = x' ⟨d, hd⟩
    · rw [if_pos hx, one_mul, if_pos ⟨hx, hy⟩]
    · rw [if_neg hx, zero_mul, if_neg fun h => hx h.1]
  · rw [if_neg (fun h => hy (hCY.mp h)), if_neg fun h => hy h.2]

/-- **Interventional transfer.** For [the response model](hyp:G,hlat,hG,M), [an intervention on
observed variables](hyp:X,hObs,hFix), [an outcome set of observed nodes disjoint from
it](hyp:Y,hY,hYX), [fixed values](hyp:s0), [intervention values](hyp:t) and [outcome
values](hyp:y), [the post-intervention probability of the outcome values equals the
PearlDoCalculus model's probability of their first components under the intervention setting the
intervention set to the first components of the intervention values](goal). -/
theorem respSCM_doKernelY_singleton (hG : G.isStandard) (M : G.toPearlDAG.CausalModel α)
    (X : Finset N) (hObs : ∀ D ∈ X, SWIGNode.random D ∈ G.observed)
    (hFix : ∀ D ∈ X, SWIGNode.fixed D ∉ G.fixed)
    (Y : Finset (SWIGNode N)) (hY : Y ⊆ G.observed) (hYX : ∀ D ∈ X, SWIGNode.random D ∉ Y)
    (s0 : ValuesOn G.fixed (swigΩ (RespΩ G hlat α)))
    (t : ValuesOn (X.image SWIGNode.random) (swigΩ (RespΩ G hlat α)))
    (y : ValuesOn Y (swigΩ (RespΩ G hlat α))) :
    (respSCM G hlat hG M).doKernelY X hObs hFix Y hY s0 t {y} =
      (DoCalculus.doModel M X (tFst G hlat t)).marginal (SWIGNode.randomIndex Y)
        (yFst G hlat y) :=
  (respSCM_doKernelY_singleton_eq_sum G hlat hG M X hObs hFix Y hY hYX s0 t y).trans
    (doModel_marginal_eq_sum_lat G M X hObs (tFst G hlat t) (SWIGNode.randomIndex Y)
      (fun _ hn => hY (SWIGNode.mem_randomIndex.mp hn)) (yFst G hlat y)).symm

end Transfer

end Causalean.SCM.ID.Completeness
