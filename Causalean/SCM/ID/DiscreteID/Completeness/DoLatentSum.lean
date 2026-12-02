/-
Copyright (c) 2026 Johan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan, Claude
-/

module

public import Causalean.SCM.ID.Backdoor
public import Causalean.SCM.ID.DiscreteID.Completeness.LatentSum
public import Causalean.SCM.ID.DiscreteID.Mass

/-! # The post-intervention point mass as a finite sum

For a structural causal model whose value spaces are finite with measurable singletons, an
intervention `do(X = t)` and an observed outcome set `Y` disjoint from the random copies of
`X`, the probability that `Y` takes the values `y` under the intervention is a sum over the
assignments `x` of all observed nodes that equal `t` on the random copies of `X` and `y` on
`Y`. Each such `x` contributes the probability, under the product law of the latent
variables, that every structural equation outside the random copies of `X` holds at `x`
(`doKernelY_singleton_eq_sum`). This is the truncated factorisation in Causalean's terms:
the equations of the intervened variables are dropped and their values are pinned to `t`.

**How.** `doKernelY` is the outcome marginal of the observational law of the split model
`M.fixSet X` at the fixed values that extend the base values by `t`. In the split model the
random copies of `X` have no children (`splitMono_parents_char`), so the observed nodes off
those copies form a set `P` closed under observed parents. The outcome marginal is a fibre
sum of the `P`-marginal (`singletonMass_map_eq_sum_fiber`), and the `P`-marginal at an
assignment is the latent-product mass of local consistency on `P`
(`obsKernel_marginal_singleton_eq_latentProduct_agree`, `evalMap_agree_iff_localConsistent`).
At a node off the copies of `X`, local consistency in the split model is local consistency in
the base model at the assignment pinned to `t` (`localConsistent_fixSet_iff`). Finally the
assignments of `P` are in bijection with the observed assignments pinned to `t`
(`pinnedExtend`, `sum_eq_sum_pinned`).

## Main results

* `pinnedExtend`
* `sum_eq_sum_pinned`
* `doKernelY_singleton_eq_sum`
-/

@[expose] public section

open Causalean.Graph
open Causalean.Mathlib.MeasureTheory

namespace Causalean.SCM

open scoped MeasureTheory ProbabilityTheory ENNReal BigOperators
open MeasureTheory ProbabilityTheory

variable {N : Type*} [DecidableEq N] [Fintype N]
variable {Ω : N → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- For [a finite set of nodes](hyp:I), [a second finite set of nodes](hyp:Xr), [values on
the nodes of the first set outside the second](hyp:z) and [values on the second set](hyp:t),
[the pinned extension](goal) assigns to each node of the first set its value from the second
assignment if the node lies in the second set, and its value from the first assignment
otherwise. -/
def pinnedExtend {I Xr : Finset (SWIGNode N)}
    (z : ValuesOn (I.filter (· ∉ Xr)) (swigΩ Ω)) (t : ValuesOn Xr (swigΩ Ω)) :
    ValuesOn I (swigΩ Ω) :=
  fun v =>
    if h : v.val ∈ Xr then t ⟨v.val, h⟩
    else z ⟨v.val, Finset.mem_filter.mpr ⟨v.property, h⟩⟩

omit [Fintype N] in
/-- Restricting a pinned extension to the nodes outside the pinned set gives back the
values it extended. -/
theorem valuesProjection_pinnedExtend {I Xr : Finset (SWIGNode N)}
    (z : ValuesOn (I.filter (· ∉ Xr)) (swigΩ Ω)) (t : ValuesOn Xr (swigΩ Ω)) :
    valuesProjection (Finset.filter_subset _ I) (pinnedExtend z t) = z := by
  funext v
  have hv : v.val ∉ Xr := (Finset.mem_filter.mp v.property).2
  simp only [valuesProjection, pinnedExtend, dif_neg hv]

omit [Fintype N] in
/-- An assignment that agrees with the pinned values on the pinned set is the pinned
extension of its restriction to the other nodes. -/
theorem pinnedExtend_valuesProjection {I Xr : Finset (SWIGNode N)}
    (x : ValuesOn I (swigΩ Ω)) (t : ValuesOn Xr (swigΩ Ω))
    (hx : ∀ v (hvI : v ∈ I) (hv : v ∈ Xr), x ⟨v, hvI⟩ = t ⟨v, hv⟩) :
    pinnedExtend (valuesProjection (Finset.filter_subset _ I) x) t = x := by
  funext v
  unfold pinnedExtend
  split_ifs with h
  · exact (hx v.val v.property h).symm
  · rfl

omit [Fintype N] [∀ n, MeasurableSpace (Ω n)] in
/-- A pinned extension takes the pinned values on the pinned set. -/
theorem pinnedExtend_of_mem {I Xr : Finset (SWIGNode N)}
    (z : ValuesOn (I.filter (· ∉ Xr)) (swigΩ Ω)) (t : ValuesOn Xr (swigΩ Ω))
    {v : SWIGNode N} (hvI : v ∈ I) (hv : v ∈ Xr) :
    pinnedExtend z t ⟨v, hvI⟩ = t ⟨v, hv⟩ := by
  simp only [pinnedExtend, dif_pos hv]

open Classical in
/-- For [finite value spaces](hyp:Ω), [a finite set of nodes](hyp:I), [a second set of
nodes](hyp:Xr), [values on the second set](hyp:t) and [a function of the values on the nodes
of the first set outside the second](hyp:g), [the sum of the function over all such values
equals the sum, over the assignments of the first set that agree with the pinned values on
the second set, of the function at their restriction](goal). -/
theorem sum_eq_sum_pinned {β : Type*} [AddCommMonoid β] [∀ n, Fintype (Ω n)]
    {I Xr : Finset (SWIGNode N)} (t : ValuesOn Xr (swigΩ Ω))
    (g : ValuesOn (I.filter (· ∉ Xr)) (swigΩ Ω) → β) :
    ∑ z, g z =
      ∑ x : ValuesOn I (swigΩ Ω),
        if ∀ v (hvI : v ∈ I) (hv : v ∈ Xr), x ⟨v, hvI⟩ = t ⟨v, hv⟩ then
          g (valuesProjection (Finset.filter_subset _ I) x)
        else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun z => pinnedExtend z t)
    (fun x => valuesProjection (Finset.filter_subset _ I) x) ?_ ?_ ?_ ?_ ?_
  · intro z _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro v hvI hv
    exact pinnedExtend_of_mem z t hvI hv
  · intro x _
    exact Finset.mem_univ _
  · intro z _
    exact valuesProjection_pinnedExtend z t
  · intro x hx
    exact pinnedExtend_valuesProjection x t (Finset.mem_filter.mp hx).2
  · intro z _
    rw [valuesProjection_pinnedExtend]

open Classical in
/-- **The post-intervention point mass as a sum.** For [a structural causal model whose value
spaces are finite with measurable singletons](hyp:M), [an intervention set](hyp:X) [whose
random copies are observed](hyp:hObs) [and whose fixed copies are not already
fixed](hyp:hFix), [an observed outcome set](hyp:Y,hY) [containing no random copy of an
intervened variable](hyp:hYX), [base fixed values](hyp:s0), [intervention values](hyp:t) and
[outcome values](hyp:y), [the probability that the outcomes take those values under the
intervention is the sum, over the assignments of all observed nodes that take the
intervention values on the random copies of the intervened variables and the outcome values
on the outcomes, of the probability under the latent law that every structural equation off
the random copies of the intervened variables holds at that assignment](goal). -/
theorem doKernelY_singleton_eq_sum
    [∀ n, Fintype (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
    (M : Causalean.SCM N Ω) (X : Finset N)
    (hObs : ∀ D ∈ X, SWIGNode.random D ∈ M.observed)
    (hFix : ∀ D ∈ X, SWIGNode.fixed D ∉ M.fixed)
    (Y : Finset (SWIGNode N)) (hY : Y ⊆ M.observed)
    (hYX : ∀ D ∈ X, SWIGNode.random D ∉ Y)
    (s0 : M.FixedValues) (t : ValuesOn (X.image SWIGNode.random) (swigΩ Ω))
    (y : ValuesOn Y (swigΩ Ω)) :
    M.doKernelY X hObs hFix Y hY s0 t ({y} : Set (ValuesOn Y (swigΩ Ω))) =
      ∑ x : M.ObservedValues,
        if (∀ v (hvo : v ∈ M.observed) (hv : v ∈ X.image SWIGNode.random),
              x ⟨v, hvo⟩ = t ⟨v, hv⟩) ∧
            (∀ v (hv : v ∈ Y), x ⟨v, hY hv⟩ = y ⟨v, hv⟩) then
          M.latentProduct {ℓ | ∀ v (hv : v ∈ M.observed),
            v ∉ X.image SWIGNode.random → M.localConsistent s0 x v hv ℓ}
        else 0 := by
  classical
  set P := M.observed.filter (· ∉ X.image SWIGNode.random) with hP
  have hPo : P ⊆ M.observed := Finset.filter_subset _ _
  have hYP : Y ⊆ P := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hY hv, ?_⟩
    intro hvX
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hvX
    exact hYX D hD hv
  set F := M.fixSet X hObs hFix with hF
  set sW := M.fixSetExtend X hObs hFix s0 t with hsW
  have hPF : P ⊆ F.observed := hPo
  -- In the split model, the observed nodes off the random copies of `X` are closed under
  -- observed parents: a random copy of an intervened variable is nobody's parent there.
  have hclosed : F.ObsParentClosed P := by
    refine ⟨hPF, ?_⟩
    intro v _ w hw hedge
    refine Finset.mem_filter.mpr ⟨hw, ?_⟩
    intro hwX
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hwX
    have hpar : SWIGNode.random D ∈
        (M.toSWIGGraph.splitMono X hObs hFix).dag.parents v :=
      F.dag.mem_parents.mpr hedge
    rcases (SWIGGraph.splitMono_parents_char M.toSWIGGraph X hObs hFix v _).mp hpar with
      ⟨_, hne⟩ | ⟨_, _, heq, _⟩
    · exact hne D hD rfl
    · cases heq
  -- Step 1: `doKernelY` at `t` is the outcome marginal of the `P`-marginal of the split law.
  have hstep1 : M.doKernelY X hObs hFix Y hY s0 t ({y} : Set (ValuesOn Y (swigΩ Ω))) =
      (((F.obsKernel sW).map (valuesProjection hPF)).map (valuesProjection hYP))
        ({y} : Set (ValuesOn Y (swigΩ Ω))) := by
    rw [Measure.map_map (measurable_valuesProjection hYP) (measurable_valuesProjection hPF)]
    unfold doKernelY
    rw [Kernel.map_apply _ (measurable_valuesProjection _), Kernel.comap_apply]
    rfl
  -- Step 2: the fibre sum over `P`-assignments, reindexed by pinned observed assignments.
  rw [hstep1, ← ID.DiscreteID.singletonMass_apply,
    ID.DiscreteID.singletonMass_map_eq_sum_fiber _ (measurable_valuesProjection hYP),
    sum_eq_sum_pinned (I := M.observed) (Xr := X.image SWIGNode.random) t]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hpin : ∀ v (hvo : v ∈ M.observed) (hv : v ∈ X.image SWIGNode.random),
      x ⟨v, hvo⟩ = t ⟨v, hv⟩
  swap
  · rw [if_neg hpin, if_neg (fun h => hpin h.1)]
  rw [if_pos hpin]
  have hYiff : valuesProjection hYP (valuesProjection hPo x) = y ↔
      ∀ v (hv : v ∈ Y), x ⟨v, hY hv⟩ = y ⟨v, hv⟩ := by
    constructor
    · intro h v hv
      exact congrFun h ⟨v, hv⟩
    · intro h
      funext v
      exact h v.val v.property
  by_cases hYc : ∀ v (hv : v ∈ Y), x ⟨v, hY hv⟩ = y ⟨v, hv⟩
  swap
  · rw [if_neg (fun h => hYc (hYiff.mp h)), if_neg (fun h => hYc h.2)]
  rw [if_pos (hYiff.mpr hYc), if_pos ⟨hpin, hYc⟩, ID.DiscreteID.singletonMass_apply]
  -- Step 3: the `P`-marginal mass is the latent mass of local consistency on `P`.
  have hmass := obsKernel_marginal_singleton_eq_latentProduct_agree F sW hPF
    (x : F.ObservedValues)
  refine hmass.trans ?_
  congr 1
  ext ℓ
  have hagree := F.evalMap_agree_iff_localConsistent sW P hclosed x ℓ
  have hpinW : ∀ D (hD : D ∈ X),
      x ⟨SWIGNode.random D, hObs D hD⟩ =
        sW ⟨SWIGNode.fixed D,
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨D, hD, rfl⟩)⟩ := by
    intro D hD
    rw [hpin (SWIGNode.random D) (hObs D hD) (Finset.mem_image.mpr ⟨D, hD, rfl⟩)]
    exact (fixSetExtend_apply_new_fixed M X hObs hFix s0 t hD).symm
  have hproj : M.fixSetProj X hObs hFix sW = s0 := fixSetProj_fixSetExtend M X hObs hFix s0 t
  have hloc : ∀ v (hvP : v ∈ P),
      F.localConsistent sW x v (hPF hvP) ℓ ↔
        M.localConsistent s0 x v (hPo hvP) ℓ := fun v hvP =>
    localConsistent_fixSet_iff M X hObs hFix sW s0 x x v (hPF hvP) (hPo hvP)
      (Finset.mem_filter.mp hvP).2 (fun _ _ => rfl) hpinW hproj ℓ
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hEval v hv hvX
    have hvP : v ∈ P := Finset.mem_filter.mpr ⟨hv, hvX⟩
    exact (hloc v hvP).mp (hagree.mp (fun w hw => hEval ⟨w, hw⟩) v hvP)
  · intro hLocal w
    exact hagree.mpr (fun v hvP => (hloc v hvP).mpr
      (hLocal v (hPo hvP) (Finset.mem_filter.mp hvP).2)) w.val w.property

end Causalean.SCM
