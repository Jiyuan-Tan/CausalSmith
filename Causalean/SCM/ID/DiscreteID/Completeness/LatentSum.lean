/-
Copyright (c) 2026 Johan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan, Claude
-/

module

public import Causalean.SCM.ID.Density.MassBridge
public import Causalean.SCM.ID.Density.QMass.LatentBlocks

/-! # The observational point mass as a finite sum over latent values

For a structural causal model whose value spaces are finite with measurable singletons, the
probability of an observed assignment is a finite sum over the assignments of the latent
variables: each latent assignment contributes the product of its latent probabilities when
every structural equation holds at the observed assignment, and nothing otherwise
(`obsKernel_singleton_eq_sum`).

**How.** The observed point mass is the latent-product mass of the latent assignments whose
evaluation agrees with the observed assignment
(`obsKernel_marginal_singleton_eq_latentProduct_agree` on all observed nodes). On the set of
all observed nodes, agreement is local consistency at every node
(`evalMap_agree_iff_localConsistent`). A finite measurable-singleton space splits a set into
its points (`MeasureTheory.sum_measure_singleton`), and the latent product of a point is the
product of the latent laws (`latentProduct_singleton_eq_prod`).

This is the first step of the completeness of `idAlgorithm` for Causalean's own
identifiability: it lets the observed law of a structural causal model be compared with a
finite product formula.

## Main results

* `obsKernel_singleton_eq_latentProduct_localConsistent`
* `latentProduct_eq_sum`
* `obsKernel_singleton_eq_sum`
-/

public section

open Causalean.Graph
open Causalean.Mathlib.MeasureTheory

namespace Causalean.SCM

open scoped MeasureTheory ProbabilityTheory ENNReal BigOperators
open MeasureTheory ProbabilityTheory

variable {N : Type*} [DecidableEq N] [Fintype N]
variable {Ω : N → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- For [a structural causal model whose value spaces are finite with measurable
singletons](hyp:M), [a fixed-value assignment](hyp:s) and [an assignment of all observed
nodes](hyp:x), [the observational probability of that assignment equals the probability,
under the product law of the latent variables, that every structural equation holds at that
assignment](goal). -/
theorem obsKernel_singleton_eq_latentProduct_localConsistent
    [∀ n, MeasurableSingletonClass (Ω n)]
    (M : Causalean.SCM N Ω) (s : M.FixedValues) (x : M.ObservedValues) :
    M.obsKernel s ({x} : Set M.ObservedValues) =
      M.latentProduct
        {ℓ | ∀ v (hv : v ∈ M.observed), M.localConsistent s x v hv ℓ} := by
  classical
  have hobs : M.observed ⊆ M.observed := fun ⦃_⦄ hv => hv
  have hclosed : M.ObsParentClosed M.observed :=
    ⟨hobs, fun _v _hv _w hw _hedge => hw⟩
  have hmass := obsKernel_marginal_singleton_eq_latentProduct_agree
    M s (P := M.observed) hobs x
  have hproj_id :
      (valuesProjection (Ω := swigΩ Ω) hobs
        : ValuesOn M.observed (swigΩ Ω) → ValuesOn M.observed (swigΩ Ω)) = id := by
    funext ξ
    rfl
  rw [hproj_id, Measure.map_id] at hmass
  rw [show x = id x from rfl, hmass]
  congr 1
  ext ℓ
  constructor
  · intro hEval
    exact (M.evalMap_agree_iff_localConsistent s M.observed hclosed x ℓ).mp
      (fun v hv => hEval ⟨v, hv⟩)
  · intro hLocal v
    exact (M.evalMap_agree_iff_localConsistent s M.observed hclosed x ℓ).mpr
      hLocal v.val v.property

open Classical in
/-- For [a structural causal model whose value spaces are finite with measurable
singletons](hyp:M) and [a set of latent assignments](hyp:E), [the probability of that set
under the product law of the latent variables is the sum, over the latent assignments in the
set, of the product of their latent probabilities](goal). -/
theorem latentProduct_eq_sum
    [∀ n, Fintype (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
    (M : Causalean.SCM N Ω) (E : Set M.LatentValues) :
    M.latentProduct E =
      ∑ ℓ : M.LatentValues,
        if ℓ ∈ E then
          ∏ u : {u // u ∈ M.unobserved}, M.latentDist u ({ℓ u} : Set (swigΩ Ω u.val))
        else 0 := by
  have hset :
      ((Finset.univ.filter (· ∈ E) : Finset M.LatentValues) : Set M.LatentValues) = E := by
    ext ℓ
    simp
  rw [← hset, ← MeasureTheory.sum_measure_singleton, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  by_cases h : ℓ ∈ E <;> simp [h, latentProduct_singleton_eq_prod]

open Classical in
/-- **The observational point mass as a sum over latent values.** For [a structural causal
model whose value spaces are finite with measurable singletons](hyp:M), [a fixed-value
assignment](hyp:s) and [an assignment of all observed nodes](hyp:x), [the observational
probability of that assignment is the sum, over all assignments of the latent variables, of
the product of the latent probabilities of that latent assignment, counted only when every
structural equation holds at the observed assignment and that latent assignment](goal). -/
theorem obsKernel_singleton_eq_sum
    [∀ n, Fintype (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
    (M : Causalean.SCM N Ω) (s : M.FixedValues) (x : M.ObservedValues) :
    M.obsKernel s ({x} : Set M.ObservedValues) =
      ∑ ℓ : M.LatentValues,
        if ∀ v (hv : v ∈ M.observed), M.localConsistent s x v hv ℓ then
          ∏ u : {u // u ∈ M.unobserved}, M.latentDist u ({ℓ u} : Set (swigΩ Ω u.val))
        else 0 := by
  rw [obsKernel_singleton_eq_latentProduct_localConsistent, latentProduct_eq_sum]
  exact Finset.sum_congr rfl fun ℓ _ => by congr

end Causalean.SCM
