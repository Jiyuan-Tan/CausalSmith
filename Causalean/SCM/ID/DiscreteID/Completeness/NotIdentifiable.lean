/-
Copyright (c) 2026 Johan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan, Claude
-/

module

public import Causalean.SCM.ID.DiscreteID.Checker
public import Causalean.SCM.ID.DiscreteID.Completeness.CheckerAgreement
public import Causalean.SCM.ID.DiscreteID.Completeness.RespDo

/-! # Completeness of `idAlgorithm` for Causalean's identifiability

For a standard SWIG graph in which every observed node has a latent parent, if `idAlgorithm`
returns false then the interventional query is not `IdentifiableUnder` the class of standard,
positive structural causal models on the graph, for some finite, nonempty, discrete value
spaces for which that class is nonempty (`not_identifiableUnder_of_idAlgorithm_eq_false`).
With soundness (`idAlgorithm_sound`), `idAlgorithm` returns true exactly when the query is
identifiable for every such family of value spaces
(`idAlgorithm_eq_true_iff_identifiableUnder`).

**How.** By the checker agreement (`idAlgorithm_eq_idCheck`), PearlDoCalculus's `idCheck`
returns false on the translated graph, so there is a hedge (`Hedge.idCheck_false_hedge`) and
the effect is not identifiable with the parity value types `PM.Val2`
(`Hedge.PM.hedge_not_ident_Y`). That gives two PearlDoCalculus models with the same observed
marginal, positive at every point, whose post-intervention marginals differ at some
assignment. Their response models (`respSCM`) are standard, positive and observationally
equivalent (`respSCM_discretePositive`, `respSCM_obsEquiv`), and their post-intervention laws
are the PearlDoCalculus ones (`respSCM_doKernelY_singleton`), so they differ at the lifted
assignment (`liftVals`).

The hypothesis that every observed node has a latent parent is not proved necessary here, but
it cannot simply be dropped (counterexample, not formalized): take observed `x, r, y`, a latent
`u`, edges `u → x`, `u → r`, `x → r`, `r → y`, `X = {x}` and `Y = {y}`. The sets `{r}` and
`{x, r}` form a hedge, so `idAlgorithm` returns false. But `y` has no latent parent, so in a
positive model it is a deterministic function of `r` and its value space has one element;
the query is then identified for every inhabited class.

## Main results

* `not_identifiableUnder_of_idAlgorithm_eq_false`
* `idAlgorithm_eq_true_iff_identifiableUnder`
-/

@[expose] public section

noncomputable section

open Causalean.Graph Causalean.Mathlib.MeasureTheory Causalean.SCM.ID.DiscreteID

namespace Causalean.SCM.ID.Completeness

universe u v

variable {N : Type u} [DecidableEq N] [Fintype N]

omit [Fintype N] in
/-- A base variable whose random copy lies in the random copies of a set lies in the set. -/
theorem mem_of_random_mem_image {X : Finset N} {n : N}
    (h : SWIGNode.random n ∈ X.image SWIGNode.random) : n ∈ X := by
  obtain ⟨d, hd, hdn⟩ := Finset.mem_image.mp h
  injection hdn with e
  exact e ▸ hd

section Lift

variable (G : SWIGGraph N) (hlat : ∀ w ∈ G.observed, ∃ ℓ ∈ G.unobserved, G.dag.edge ℓ w)
variable {α : N → Type v}

/-- For [a set of observed nodes](hyp:S,hS) and [a value for each variable whose random copy lies
in the set](hyp:b), [the values of the set in the response model](goal) with those first
components and trivial response parts. -/
def liftVals {S : Finset (SWIGNode N)} (hS : S ⊆ G.observed)
    (b : ∀ n, SWIGNode.random n ∈ S → α n) : ValuesOn S (swigΩ (RespΩ G hlat α))
  | ⟨SWIGNode.random n, h⟩ => (respEquiv G hlat n).symm (b n h, respFnsObs G hlat (hS h))
  | ⟨SWIGNode.fixed _, h⟩ =>
    False.elim (by obtain ⟨k, hk⟩ := G.observed_is_random _ (hS h); cases hk)

end Lift

/-- **Completeness of `idAlgorithm` for Causalean's identifiability, when every observed node
has a latent parent.** For [a standard SWIG graph](hyp:G,hG) in which [every observed node has a
latent parent](hyp:hlat), [an intervention set and an outcome set of observed nodes, disjoint
from it](hyp:X,Y,hX,hY,hXY), and [enough fuel](hyp:fuel,hfuel), if [the identification
algorithm returns false](hyp:h), then [there are finite, nonempty, discrete value spaces for
which some standard, positive structural causal model has the graph, and the post-intervention
law of the outcomes is not identified from the observational law over that class](goal).

The value spaces are those of the response models built from the parity countermodels of
PearlDoCalculus: an observed variable takes its parity-model value, and a latent variable also
carries the response functions of the observed variables that chose it. -/
theorem not_identifiableUnder_of_idAlgorithm_eq_false
    (G : SWIGGraph N) (hG : G.isStandard)
    (hlat : ∀ w ∈ G.observed, ∃ ℓ ∈ G.unobserved, G.dag.edge ℓ w)
    (X : Finset N) (Y : Finset (SWIGNode N))
    (hX : ∀ d ∈ X, SWIGNode.random d ∈ G.observed)
    (hY : Y ⊆ G.observed) (hXY : ∀ d ∈ X, SWIGNode.random d ∉ Y)
    (fuel : ℕ) (hfuel : Fintype.card N + 1 ≤ fuel)
    (h : idAlgorithm fuel G X Y = false) :
    ∃ (Ω : N → Type u) (_ : ∀ n, MeasurableSpace (Ω n)) (_ : ∀ n, Fintype (Ω n))
      (_ : ∀ n, Nonempty (Ω n)) (_ : ∀ n, MeasurableSingletonClass (Ω n))
      (_ : ∀ n, StandardBorelSpace (Ω n)),
      (∃ M : Causalean.SCM N Ω, M.toSWIGGraph = G ∧ StandardDiscretePositive M) ∧
      ¬ IdentifiableUnder G (fun _ => True) StandardDiscretePositive
          (interventionalQuery (Ω := Ω) X Y) := by
  classical
  have hXO : X ⊆ G.pearlLatentsᶜ := fun d hd => by
    rw [Finset.mem_compl, G.mem_pearlLatents, not_not]
    exact hX d hd
  rw [idAlgorithm_eq_idCheck G hG X Y hX hY hXY fuel hfuel] at h
  obtain ⟨F, F', hH⟩ := Hedge.idCheck_false_hedge _ _ _ _ hXO h
  have hni := Hedge.PM.hedge_not_ident_Y G.toPearlDAG G.pearlLatents hH G.pearlLatents_root
    (fun v hv => Finset.mem_compl.mp (hXO hv))
    (fun n hn => by
      rw [G.mem_pearlLatents, not_not]
      exact hY (SWIGNode.mem_randomIndex.mp hn))
    (fun n hn hnX => hXY n hnX (SWIGNode.mem_randomIndex.mp hn))
  unfold Identification.Identifiable at hni
  push Not at hni
  obtain ⟨M₁, M₂, hM, hpos, t, hne⟩ := hni
  have hFix : ∀ D ∈ X, SWIGNode.fixed D ∉ G.fixed := fun D _ hD => by
    rw [show G.fixed = ∅ from hG] at hD
    exact Finset.notMem_empty _ hD
  have hpos₂ : ∀ a, M₂.marginal G.pearlLatentsᶜ a ≠ 0 := fun a => by
    rw [← hM]
    exact hpos a
  refine ⟨RespΩ G hlat (Hedge.PM.Val2 G.pearlLatents), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    ⟨respSCM G hlat hG M₁, rfl, hG, respSCM_discretePositive G hlat hG M₁ hpos⟩,
    fun hid => hne ?_⟩
  have hq := hid (respSCM G hlat hG M₁) (respSCM G hlat hG M₂) rfl rfl trivial trivial
    ⟨hG, respSCM_discretePositive G hlat hG M₁ hpos⟩
    ⟨hG, respSCM_discretePositive G hlat hG M₂ hpos₂⟩
    (respSCM_obsEquiv G hlat hG M₁ M₂ hM)
  have hXobs : X.image SWIGNode.random ⊆ G.observed := fun v hv => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    exact hX d hd
  set tC := liftVals G hlat hXobs
    (fun n hn => t ⟨n, Finset.mem_union_right _ (mem_of_random_mem_image hn)⟩) with htC
  set yC := liftVals G hlat hY
    (fun n hn => t ⟨n, Finset.mem_union_left _ (SWIGNode.mem_randomIndex.mpr hn)⟩) with hyC
  have hk := congrArg (fun κ => κ tC ({yC} : Set _)) hq
  rw [interventionalQuery_eq_doKernelY_of_valid X Y (respSCM G hlat hG M₁) ⟨hX, hFix, hY, hG⟩,
    interventionalQuery_eq_doKernelY_of_valid X Y (respSCM G hlat hG M₂)
      ⟨hX, hFix, hY, hG⟩] at hk
  exact (respSCM_doKernelY_singleton G hlat hG M₁ X hX hFix Y hY hXY _ tC yC).symm.trans
    (hk.trans (respSCM_doKernelY_singleton G hlat hG M₂ X hX hFix Y hY hXY _ tC yC))

/-- **`idAlgorithm` decides Causalean's identifiability, when every observed node has a latent
parent.** For [a standard SWIG graph](hyp:G,hG) in which [every observed node has a latent
parent](hyp:hlat), [an intervention set and an outcome set of observed nodes, disjoint from
it](hyp:X,Y,hX,hY,hXY), and [enough fuel](hyp:fuel,hfuel), [the identification algorithm returns
true exactly when, for all finite, nonempty, discrete value spaces for which some standard,
positive structural causal model has the graph, the post-intervention law of the outcomes is
identified from the observational law over that class](goal).

The forward direction is the soundness of the algorithm (`idAlgorithm_sound`); the backward
direction is `not_identifiableUnder_of_idAlgorithm_eq_false`. -/
theorem idAlgorithm_eq_true_iff_identifiableUnder
    (G : SWIGGraph N) (hG : G.isStandard)
    (hlat : ∀ w ∈ G.observed, ∃ ℓ ∈ G.unobserved, G.dag.edge ℓ w)
    (X : Finset N) (Y : Finset (SWIGNode N))
    (hX : ∀ d ∈ X, SWIGNode.random d ∈ G.observed)
    (hY : Y ⊆ G.observed) (hXY : ∀ d ∈ X, SWIGNode.random d ∉ Y)
    (fuel : ℕ) (hfuel : Fintype.card N + 1 ≤ fuel) :
    idAlgorithm fuel G X Y = true ↔
      ∀ (Ω : N → Type u) [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (Ω n)]
        [∀ n, Nonempty (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
        [∀ n, StandardBorelSpace (Ω n)],
        (∃ M : Causalean.SCM N Ω, M.toSWIGGraph = G ∧ StandardDiscretePositive M) →
          IdentifiableUnder G (fun _ => True) StandardDiscretePositive
            (interventionalQuery (Ω := Ω) X Y) := by
  constructor
  · intro h Ω _ _ _ _ _ hne
    exact idAlgorithm_sound fuel G X Y hG hne h
  · intro hall
    by_contra hc
    obtain ⟨Ω, _, _, _, _, _, hne, hni⟩ := not_identifiableUnder_of_idAlgorithm_eq_false G hG
      hlat X Y hX hY hXY fuel hfuel (Bool.eq_false_iff.mpr hc)
    exact hni (hall Ω hne)

end Causalean.SCM.ID.Completeness
