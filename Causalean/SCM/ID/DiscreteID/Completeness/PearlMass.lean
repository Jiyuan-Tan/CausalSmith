/-
Copyright (c) 2026 Johan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan, Claude
-/

module

public import PearlDoCalculus.DoCalculus
public import PearlDoCalculus.Soundness.AncestralReduction

/-! # PearlDoCalculus's marginals as finite sums of kernel products

In PearlDoCalculus, a causal model on a graph assigns a kernel to every vertex, and its joint
law at a full assignment is the product of the kernel factors (`fullJoint_apply_prod`). With
finite value types, the marginal on a set `S` at an assignment `a` is therefore the finite sum,
over the full assignments that restrict to `a`, of that product (`marginal_apply_eq_sum`).
Under the intervention `do(X = x)`, the factors on `X` become indicators of `x`
(`kfac_doModel`), so the post-intervention marginal is the sum over the full assignments that
restrict to `x` on `X` and to `a` on `S` of the product of the original factors off `X`
(`doModel_marginal_apply_eq_sum`).

These are the PearlDoCalculus side of the comparison between PearlDoCalculus's models and
Causalean's structural causal models in the completeness of `idAlgorithm` for Causalean's
identifiability; the Causalean side is `obsKernel_singleton_eq_sum` and
`doKernelY_singleton_eq_sum`.

## Main results

* `instFintypeAssignment`
* `marginal_apply_eq_sum`
* `doModel_marginal_apply_eq_sum`
-/

@[expose] public section

namespace Causalean.SCM.ID.Completeness

open PearlDoCalculus DAG DAG.CausalModel DoCalculus

variable {V : Type*} [DecidableEq V] [Fintype V] {G : PearlDoCalculus.DAG V}
variable {α : V → Type*} [∀ v, Fintype (α v)]

/-- For [finite value types](hyp:α) and [a finite vertex set](hyp:S), [the assignments of
values to the vertices of the set form a finite type](goal). -/
instance instFintypeAssignment (S : Finset V) : Fintype (Assignment (α := α) S) :=
  inferInstanceAs (Fintype (∀ v : {v // v ∈ S}, α v.1))

omit [DecidableEq V] [∀ v, Fintype (α v)] in
/-- Two assignments restricted from a full assignment agree exactly when they agree at every
vertex of the smaller set. -/
theorem restrict_eq_iff {S : Finset V} (u : Assignment (α := α) (Finset.univ : Finset V))
    (a : Assignment (α := α) S) :
    u.restrict (Finset.subset_univ S) = a ↔
      ∀ v (hv : v ∈ S), u ⟨v, Finset.mem_univ v⟩ = a ⟨v, hv⟩ := by
  constructor
  · intro h v hv
    exact congrFun h ⟨v, hv⟩
  · intro h
    funext v
    exact h v.1 v.2

open Classical in
/-- **A marginal as a finite sum.** For [a causal model on a graph with finite value
types](hyp:M), [a vertex set](hyp:S) and [an assignment of it](hyp:a), [the marginal
probability of the assignment is the sum, over the full assignments that restrict to it, of
the product of all kernel factors at the full assignment](goal). -/
theorem marginal_apply_eq_sum (M : G.CausalModel α) (S : Finset V)
    (a : Assignment (α := α) S) :
    M.marginal S a =
      ∑ u : Assignment (α := α) (Finset.univ : Finset V),
        if u.restrict (Finset.subset_univ S) = a then ∏ v, kfac M Finset.univ u v else 0 := by
  rw [CausalModel.marginal, PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [fullJoint_apply_prod]
  by_cases h : u.restrict (Finset.subset_univ S) = a
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

open Classical in
/-- **A post-intervention marginal as a finite sum.** For [a causal model on a graph with finite
value types](hyp:M), [an intervention set](hyp:X) with [intervention values](hyp:x), [a vertex
set](hyp:S) and [an assignment of it](hyp:a), [the probability of the assignment under the
intervention is the sum, over the full assignments that take the intervention values on the
intervention set and restrict to the given assignment, of the product of the model's kernel
factors at the vertices outside the intervention set](goal). -/
theorem doModel_marginal_apply_eq_sum (M : G.CausalModel α) (X : Finset V)
    (x : Assignment (α := α) X) (S : Finset V) (a : Assignment (α := α) S) :
    (doModel M X x).marginal S a =
      ∑ u : Assignment (α := α) (Finset.univ : Finset V),
        if u.restrict (Finset.subset_univ X) = x ∧ u.restrict (Finset.subset_univ S) = a then
          ∏ v, (if v ∈ X then 1 else kfac M Finset.univ u v)
        else 0 := by
  rw [marginal_apply_eq_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [kfac_doModel]
  by_cases hx : u.restrict (Finset.subset_univ X) = x
  · have hprod : (∏ v, if hv : v ∈ X then
          (if u ⟨v, Finset.mem_univ v⟩ = x ⟨v, hv⟩ then (1 : ENNReal) else 0)
        else kfac M Finset.univ u v) =
        ∏ v, (if v ∈ X then 1 else kfac M Finset.univ u v) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases hv : v ∈ X
      · rw [dif_pos hv, if_pos hv, if_pos ((restrict_eq_iff u x).mp hx v hv)]
      · rw [dif_neg hv, if_neg hv]
    by_cases ha : u.restrict (Finset.subset_univ S) = a
    · rw [if_pos ha, if_pos ⟨hx, ha⟩, hprod]
    · rw [if_neg ha, if_neg (fun h => ha h.2)]
  · have hnot : ¬ ∀ v (hv : v ∈ X), u ⟨v, Finset.mem_univ v⟩ = x ⟨v, hv⟩ :=
      fun h => hx ((restrict_eq_iff u x).mpr h)
    simp only [not_forall] at hnot
    obtain ⟨v, hv, hne⟩ := hnot
    have hzero : (∏ w, if hw : w ∈ X then
          (if u ⟨w, Finset.mem_univ w⟩ = x ⟨w, hw⟩ then (1 : ENNReal) else 0)
        else kfac M Finset.univ u w) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by rw [dif_pos hv, if_neg hne])
    rw [hzero, ite_self, if_neg (fun h => hx h.1)]

end Causalean.SCM.ID.Completeness
