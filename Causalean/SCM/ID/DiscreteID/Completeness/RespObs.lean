/-
Copyright (c) 2026 Johan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan, Claude
-/

module

public import Causalean.SCM.ID.DiscreteID.Completeness.LatentSum
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlMass
public import Causalean.SCM.ID.DiscreteID.Completeness.RespModel
public import Causalean.SCM.ID.DiscreteID.Positive

/-! # Observational transfer for the response-function model

The response model `respSCM` of a PearlDoCalculus model `M` (built in `RespModel`) has the same
observed law as `M`: the probability of an observed assignment is `M`'s marginal probability,
on the observed vertices of the translated graph, of the values it assigns
(`respSCM_obsKernel_singleton`). Hence a positive observed marginal of `M` makes the response
model positive (`respSCM_discretePositive`), and two models with the same observed marginal
give observationally equivalent response models (`respSCM_obsEquiv`).

**How.** Both sides are written as the same finite sum over the values of the latent variables
(`respSCM_obsKernel_singleton_eq_sum_lat`, `marginal_obs_eq_sum_lat`): the product of the
latent kernel probabilities and, over observed variables, the kernel probability of the
observed value given the parent values (`paOf`).

* On the Causalean side, a latent assignment is a pair of latent values and response functions
  (`latOfEquiv`). The structural equation at an observed variable holds exactly when the
  response function found in its chosen latent parent returns its observed value
  (`respSCM_localConsistent_iff`). Grouping the observed variables by chosen latent parent
  (`prod_obs_eq_prod_lat`), the sum over response functions factorises, and summing out one
  response function leaves the kernel probability at the actual parent values
  (`sum_response`). `respSCM_latentSum_off` does this when the structural equations are
  required only off a set of variables, whose response functions then sum out to one
  (`sum_response_imp`); this serves the interventional transfer in `RespDo` too, and the
  observational case is the empty set.
* On the PearlDoCalculus side, a full assignment splits into latent values and the rest
  (`Equiv.piEquivPiSubtypeProd`). The observed values are pinned, and the variables that are
  neither observed nor latent have no parents and sum out to one.

## Main results

* `sum_response`, `sum_response_imp`
* `respSCM_localConsistent_iff`
* `respSCM_latentSum_off`
* `respSCM_obsKernel_singleton_eq_sum_lat`, `marginal_obs_eq_sum_lat`
* `respSCM_obsKernel_singleton`
* `respSCM_discretePositive`, `respSCM_obsEquiv`
-/

@[expose] public section

noncomputable section

open Causalean.Graph Causalean.Mathlib.MeasureTheory

namespace Causalean.SCM.ID.Completeness

open scoped ENNReal BigOperators

universe u v

variable {N : Type u} [DecidableEq N] [Fintype N]

/-- **Summing out a response function.** For [finite types of inputs and outputs](hyp:P,A),
[weights on outputs for each input, summing to one for every input](hyp:g,hg), [an input](hyp:p₀)
and [an output](hyp:a), [the sum, over all functions from inputs to outputs that send the given
input to the given output, of the product over inputs of the weight of the function's output is
the weight of the given output at the given input](goal). -/
theorem sum_response {P A : Type*} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
    (g : P → A → ℝ≥0∞) (hg : ∀ p, ∑ b, g p b = 1) (p₀ : P) (a : A) :
    ∑ f : P → A, (if f p₀ = a then ∏ p, g p (f p) else 0) = g p₀ a := by
  set h : P → A → ℝ≥0∞ :=
    fun p b => if p = p₀ then (if b = a then g p b else 0) else g p b with hh
  have hsum : ∀ f : P → A, (if f p₀ = a then ∏ p, g p (f p) else 0) = ∏ p, h p (f p) := by
    intro f
    by_cases hf : f p₀ = a
    · rw [if_pos hf]
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases hp : p = p₀
      · subst hp
        simp [hh, hf]
      · simp [hh, hp]
    · rw [if_neg hf]
      exact (Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [hh, hf])).symm
  rw [Finset.sum_congr rfl fun f _ => hsum f, ← Fintype.prod_sum,
    Fintype.prod_eq_single p₀ fun p hp => by simp [hh, hp, hg]]
  simp [hh]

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

section Transfer

variable (G : SWIGGraph N) (hlat : ∀ w ∈ G.observed, ∃ ℓ ∈ G.unobserved, G.dag.edge ℓ w)

/-- For [a SWIG graph](hyp:G), [the latent base variables](goal) are those whose random copy is
latent. -/
abbrev LatIdx : Type u := {m : N // SWIGNode.random m ∈ G.unobserved}

/-- For [a SWIG graph](hyp:G), [the observed base variables](goal) are those whose random copy
is observed. -/
abbrev ObsIdx : Type u := {n : N // SWIGNode.random n ∈ G.observed}

/-- For [a SWIG graph](hyp:G), [the latent base variables correspond one to one with the latent
nodes](goal), by taking random copies. -/
def latNodeEquiv : LatIdx G ≃ {w // w ∈ G.unobserved} where
  toFun m := ⟨SWIGNode.random m.1, m.2⟩
  invFun
    | ⟨SWIGNode.random m, h⟩ => ⟨m, h⟩
    | ⟨SWIGNode.fixed _, h⟩ =>
      False.elim (by obtain ⟨k, hk⟩ := G.unobserved_is_random _ h; cases hk)
  left_inv _ := rfl
  right_inv
    | ⟨SWIGNode.random _, _⟩ => rfl
    | ⟨SWIGNode.fixed _, h⟩ =>
      False.elim (by obtain ⟨k, hk⟩ := G.unobserved_is_random _ h; cases hk)

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat) and
[an observed base variable](hyp:n), [its chosen latent parent](goal), as a latent base
variable. -/
def latParIdx (n : ObsIdx G) : LatIdx G :=
  ⟨latPar G hlat n.1, (latPar_spec G hlat n.2).1⟩

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat) and
[a latent base variable](hyp:m), [the observed variables that chose it](goal). -/
abbrev Grp (m : LatIdx G) : Type u :=
  {w : N // SWIGNode.random w ∈ G.observed ∧ latPar G hlat w = m.1}

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat) and
[factors indexed by a latent variable and an observed variable that chose it](hyp:g), [the
product over observed variables of the factor at their chosen latent parent is the product over
latent variables of the product over the observed variables that chose them](goal). -/
theorem prod_obs_eq_prod_lat {β : Type*} [CommMonoid β]
    (g : ∀ m : LatIdx G, Grp G hlat m → β) :
    ∏ n : ObsIdx G, g (latParIdx G hlat n) ⟨n.1, n.2, rfl⟩ = ∏ m, ∏ w, g m w := by
  rw [← Fintype.prod_fiberwise (latParIdx G hlat)]
  refine Fintype.prod_congr _ _ fun m => ?_
  refine Fintype.prod_equiv
    { toFun := fun i => ⟨i.1.1, i.1.2, congrArg Subtype.val i.2⟩
      invFun := fun w => ⟨⟨w.1, w.2.1⟩, Subtype.ext w.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun i => ?_
  obtain ⟨n, hm⟩ := i
  subst hm
  rfl

variable {α : N → Type v}

/-- For [a response-function value](hyp:ω), [its first component](goal): the value of the
variable. -/
def rfst {n : N} (ω : RespΩ G hlat α n) : α n := (respEquiv G hlat n ω).1

/-- For [a response-function value](hyp:ω), [its second component](goal): the response
functions it carries. -/
def rsnd {n : N} (ω : RespΩ G hlat α n) : RespFns G hlat α n := (respEquiv G hlat n ω).2

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat),
[values of the latent variables](hyp:uL) and [response functions carried by
them](hyp:r), [the latent assignment](goal) of the response model that pairs them at each
latent node. -/
def latOf (uL : ∀ m : LatIdx G, α m.1) (r : ∀ m : LatIdx G, RespFns G hlat α m.1) :
    ValuesOn G.unobserved (swigΩ (RespΩ G hlat α)) :=
  Equiv.piCongrLeft (fun w : {w // w ∈ G.unobserved} => swigΩ (RespΩ G hlat α) w.1)
    (latNodeEquiv G) (fun m => (respEquiv G hlat m.1).symm (uL m, r m))

/-- [The latent assignment built from values and response functions](hyp:uL,r), at [the random
copy of a latent variable](hyp:m,hm), [takes the pair of that variable's value and response
functions](goal). -/
theorem latOf_apply (uL : ∀ m : LatIdx G, α m.1) (r : ∀ m : LatIdx G, RespFns G hlat α m.1)
    {m : N} (hm : SWIGNode.random m ∈ G.unobserved) :
    latOf G hlat uL r ⟨SWIGNode.random m, hm⟩ =
      (respEquiv G hlat m).symm (uL ⟨m, hm⟩, r ⟨m, hm⟩) :=
  Equiv.piCongrLeft_apply_apply (P := fun w : {w // w ∈ G.unobserved} =>
    swigΩ (RespΩ G hlat α) w.1) (e := latNodeEquiv G) _ ⟨m, hm⟩

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat),
[the latent assignments of the response model correspond one to one with pairs](goal) of values
of the latent variables and response functions carried by them. -/
def latOfEquiv :
    ((∀ m : LatIdx G, α m.1) × (∀ m : LatIdx G, RespFns G hlat α m.1)) ≃
      ValuesOn G.unobserved (swigΩ (RespΩ G hlat α)) :=
  ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    (Equiv.piCongrRight fun m : LatIdx G => (respEquiv G hlat m.1).symm)).trans
    (Equiv.piCongrLeft (fun w : {w // w ∈ G.unobserved} => swigΩ (RespΩ G hlat α) w.1)
      (latNodeEquiv G))

/-- [The correspondence of latent assignments with pairs](hyp:G,hlat), applied to [a
pair](hyp:p), [is the latent assignment built from the pair](goal). -/
theorem latOfEquiv_apply
    (p : (∀ m : LatIdx G, α m.1) × (∀ m : LatIdx G, RespFns G hlat α m.1)) :
    latOfEquiv G hlat p = latOf G hlat p.1 p.2 :=
  rfl

/-- For [a SWIG graph](hyp:G) and [a parent of a variable in the translated graph whose random
copy is not latent](hyp:hw,hu), [the random copy of the parent is observed](goal). -/
theorem observed_of_parent {n w : N} (hw : w ∈ G.toPearlDAG.parents n)
    (hu : SWIGNode.random w ∉ G.unobserved) : SWIGNode.random w ∈ G.observed := by
  have hedge : G.dag.edge (SWIGNode.random w) (SWIGNode.random n) :=
    PearlDoCalculus.DAG.mem_parents.mp hw
  rcases Finset.mem_union.mp (G.dag_edges_classified _ _ hedge).1 with h1 | h2
  · rcases Finset.mem_union.mp h1 with hfx | hob
    · obtain ⟨k, hk⟩ := G.fixed_is_fixed _ hfx
      cases hk
    · exact hob
  · exact absurd h2 hu

/-- For [a SWIG graph](hyp:G), [values of the observed variables](hyp:a), [values of the latent
variables](hyp:uL) and [a variable](hyp:n), [the parent values of the variable](goal) read from
the latent values at latent parents and from the observed values at the other parents. -/
def paOf (a : ∀ n : ObsIdx G, α n.1) (uL : ∀ m : LatIdx G, α m.1) (n : N) : PVals G α n :=
  fun w => if h : SWIGNode.random w.1 ∈ G.unobserved then uL ⟨w.1, h⟩
    else a ⟨w.1, observed_of_parent G w.2 h⟩

/-- For [an assignment of the observed nodes of the response model](hyp:x), [the values of the
observed variables](goal): the first components. -/
def xFst (x : ValuesOn G.observed (swigΩ (RespΩ G hlat α))) : ∀ n : ObsIdx G, α n.1 :=
  fun n => rfst G hlat (x ⟨SWIGNode.random n.1, n.2⟩)

variable [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)]

/-- For [the response model](hyp:G,hlat,hG,M), [an observed variable](hyp:hn) and [values of
the parents of its random copy](hyp:ξ), [the structural function returns the pair of the
response, found in the chosen latent parent, at the first components of the parent values, and
the trivial response part](goal). -/
theorem respSCM_structFun_apply (hG : G.isStandard) (M : G.toPearlDAG.CausalModel α) {n : N}
    (hn : SWIGNode.random n ∈ G.observed)
    (ξ : ∀ p : {p // p ∈ G.dag.parents (SWIGNode.random n)},
      swigΩ (RespΩ G hlat α) p.val) :
    (respSCM G hlat hG M).structFun ⟨SWIGNode.random n, hn⟩ ξ =
      (respEquiv G hlat n).symm
        (rsnd G hlat (ξ ⟨SWIGNode.random (latPar G hlat n),
            G.dag.mem_parents.mpr (latPar_spec G hlat hn).2⟩) ⟨n, hn, rfl⟩
          (fun w => rfst G hlat (ξ ⟨SWIGNode.random w.1, (random_mem_parents_iff G).mpr w.2⟩)),
         respFnsObs G hlat hn) :=
  rfl

/-- For [the response model](hyp:G,hlat,hG,M), [an assignment of its observed nodes](hyp:x),
[latent values and response functions](hyp:uL,r), [an observed variable](hyp:n) and [parent
values of its random copy that agree with the latent assignment at latent parents and with the
observed assignment at the other parents](hyp:ξ,hlatξ,hobsξ), [the structural function returns
the observed value exactly when the response function found in the chosen latent parent, applied
to the parent values, returns the variable's observed value](goal). -/
theorem respSCM_structFun_eq_iff (hG : G.isStandard) (M : G.toPearlDAG.CausalModel α)
    (x : ValuesOn G.observed (swigΩ (RespΩ G hlat α)))
    (uL : ∀ m : LatIdx G, α m.1) (r : ∀ m : LatIdx G, RespFns G hlat α m.1) (n : ObsIdx G)
    (ξ : ∀ p : {p // p ∈ G.dag.parents (SWIGNode.random n.1)}, swigΩ (RespΩ G hlat α) p.val)
    (hlatξ : ∀ m (hm : SWIGNode.random m ∈ G.unobserved) hp,
      ξ ⟨SWIGNode.random m, hp⟩ = latOf G hlat uL r ⟨SWIGNode.random m, hm⟩)
    (hobsξ : ∀ w (hw : SWIGNode.random w ∈ G.observed) hp, SWIGNode.random w ∉ G.unobserved →
      ξ ⟨SWIGNode.random w, hp⟩ = x ⟨SWIGNode.random w, hw⟩) :
    (respSCM G hlat hG M).structFun ⟨SWIGNode.random n.1, n.2⟩ ξ =
        x ⟨SWIGNode.random n.1, n.2⟩ ↔
      r (latParIdx G hlat n) ⟨n.1, n.2, rfl⟩ (paOf G (xFst G hlat x) uL n.1) =
        xFst G hlat x n := by
  have hsub := subsingleton_respFns G hlat (α := α) n.2
  rw [respSCM_structFun_apply, Equiv.symm_apply_eq, Prod.ext_iff,
    and_iff_left (Subsingleton.elim _ _)]
  have hlu := latPar_spec G hlat n.2
  rw [hlatξ (latPar G hlat n.1) hlu.1 (G.dag.mem_parents.mpr hlu.2), latOf_apply, rsnd,
    Equiv.apply_symm_apply]
  have hP : (fun w : {w // w ∈ G.toPearlDAG.parents n.1} =>
      rfst G hlat (ξ ⟨SWIGNode.random w.1, (random_mem_parents_iff G).mpr w.2⟩)) =
        paOf G (xFst G hlat x) uL n.1 := by
    funext w
    unfold paOf
    split_ifs with h
    · rw [hlatξ w.1 h, latOf_apply]
      rfl
    · rw [hobsξ w.1 (observed_of_parent G w.2 h) _ h]
      rfl
  rw [hP]
  rfl

/-- **Local consistency in the response model.** For [the response model](hyp:G,hlat,hG,M),
[an assignment of its observed nodes](hyp:x), [a latent assignment built from latent values and
response functions](hyp:uL,r) and [an observed variable](hyp:n), [the structural equation at the
variable holds exactly when the response function it finds in its chosen latent parent, applied
to its parent values, returns its observed value](goal). -/
theorem respSCM_localConsistent_iff (hG : G.isStandard) (M : G.toPearlDAG.CausalModel α)
    (s : (respSCM G hlat hG M).FixedValues)
    (x : ValuesOn G.observed (swigΩ (RespΩ G hlat α)))
    (uL : ∀ m : LatIdx G, α m.1) (r : ∀ m : LatIdx G, RespFns G hlat α m.1) (n : ObsIdx G) :
    (respSCM G hlat hG M).localConsistent s x (SWIGNode.random n.1) n.2
        (latOf G hlat uL r) ↔
      r (latParIdx G hlat n) ⟨n.1, n.2, rfl⟩ (paOf G (xFst G hlat x) uL n.1) =
        xFst G hlat x n := by
  refine (localConsistent_iff_structFun_dispatch _ _ _ _ _ _).trans
    (respSCM_structFun_eq_iff G hlat hG M x uL r n _ (fun m hm _ => dif_pos hm)
      (fun w hw _ hu => ?_))
  have hfx : SWIGNode.random w ∉ G.fixed := fun h => by
    obtain ⟨k, hk⟩ := G.fixed_is_fixed _ h
    cases hk
  exact (dif_neg hu).trans (dif_neg hfx)

/-- For [the response model](hyp:G,hlat,hG,M) and [latent values and response
functions](hyp:uL,r), [the product of the latent probabilities of the latent assignment built
from them is the product, over latent variables, of the response weights of the pairs](goal). -/
theorem respSCM_latentWeight (hG : G.isStandard) (M : G.toPearlDAG.CausalModel α)
    (uL : ∀ m : LatIdx G, α m.1) (r : ∀ m : LatIdx G, RespFns G hlat α m.1) :
    ∏ w : {w // w ∈ (respSCM G hlat hG M).unobserved},
        (respSCM G hlat hG M).latentDist w
          ({latOf G hlat uL r w} : Set (swigΩ (RespΩ G hlat α) w.val)) =
      ∏ m : LatIdx G, respWeightPair G hlat M m.2 (uL m) (r m) := by
  refine (Fintype.prod_equiv (latNodeEquiv G) _ _ fun m => ?_).symm
  change respWeightPair G hlat M m.2 (uL m) (r m) =
    (respSCM G hlat hG M).latentDist ⟨SWIGNode.random m.1, m.2⟩
      {latOf G hlat uL r ⟨SWIGNode.random m.1, m.2⟩}
  rw [respSCM_latentDist_singleton, latOf_apply, respWeight, Equiv.apply_symm_apply]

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

/-- **The observed law of the response model as a sum over latent values.** For [the response
model](hyp:G,hlat,hG,M), [a fixed-value assignment](hyp:s) and [an assignment of its observed
nodes](hyp:x), [the probability of the assignment is the sum, over values of the latent
variables, of the product of the model's latent probabilities and, over observed variables, the
model's probability of the observed value given the parent values](goal).

This is the case of `respSCM_latentSum_off` with no intervened variables. -/
theorem respSCM_obsKernel_singleton_eq_sum_lat (hG : G.isStandard)
    (M : G.toPearlDAG.CausalModel α) (s : ValuesOn G.fixed (swigΩ (RespΩ G hlat α)))
    (x : ValuesOn G.observed (swigΩ (RespΩ G hlat α))) :
    (respSCM G hlat hG M).obsKernel s {x} =
      ∑ uL : (∀ m : LatIdx G, α m.1),
        (∏ m, M.kernel m.1 (latentNoParents G m.2) (uL m)) *
          ∏ n : ObsIdx G, M.kernel n.1 (paOf G (xFst G hlat x) uL n.1) (xFst G hlat x n) := by
  have key := respSCM_latentSum_off G hlat hG M s ∅ x
  simp only [Finset.image_empty, Finset.notMem_empty, not_false_eq_true, forall_const,
    if_true] at key
  exact (obsKernel_singleton_eq_latentProduct_localConsistent (respSCM G hlat hG M) s x).trans
    key

/-- For [a SWIG graph](hyp:G) and [a variable whose random copy is not observed](hyp:h), [the
variable has no parents in the translated graph](goal), so its parent values are the empty
assignment. -/
def noPar {n : N} (h : SWIGNode.random n ∉ G.observed) : PVals G α n :=
  fun w => False.elim (h (G.observed_of_edge (PearlDoCalculus.DAG.mem_parents.mp w.2)))

omit [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)] in
/-- [The parent values of a variable whose random copy is not observed](hyp:G,h) [form a
one-point type](goal). -/
theorem subsingleton_pVals {n : N} (h : SWIGNode.random n ∉ G.observed) :
    Subsingleton (PVals G α n) :=
  ⟨fun _ _ => funext fun w =>
    False.elim (h (G.observed_of_edge (PearlDoCalculus.DAG.mem_parents.mp w.2)))⟩

omit [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)] in
/-- A variable whose random copy is latent has an unobserved random copy. -/
theorem not_observed_of_unobserved {m : N} (hm : SWIGNode.random m ∈ G.unobserved) :
    SWIGNode.random m ∉ G.observed :=
  fun h => Finset.disjoint_left.mp G.obs_unobs_disjoint h hm

omit [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)] in
/-- A variable whose random copy is observed has a random copy that is not latent. -/
theorem not_unobserved_of_observed {n : N} (hn : SWIGNode.random n ∈ G.observed) :
    SWIGNode.random n ∉ G.unobserved :=
  fun h => Finset.disjoint_left.mp G.obs_unobs_disjoint hn h

/-- For [a SWIG graph](hyp:G) and [values of the observed variables](hyp:a), [the same values as
an assignment of the observed vertices of the translated graph](goal). -/
def toPearlObs (a : ∀ n : ObsIdx G, α n.1) :
    PearlDoCalculus.DAG.CausalModel.Assignment (α := α) G.pearlLatentsᶜ :=
  fun v => a ⟨v.1, not_not.mp ((G.mem_pearlLatents).not.mp (Finset.mem_compl.mp v.2))⟩

/-- [Full assignments of the base variables](hyp:α) [are the same as PearlDoCalculus assignments
of all vertices](goal). -/
def fullEquiv :
    (∀ n, α n) ≃ PearlDoCalculus.DAG.CausalModel.Assignment (α := α) (Finset.univ : Finset N) where
  toFun u v := u v.1
  invFun u n := u ⟨n, Finset.mem_univ n⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)] in
/-- For [a PearlDoCalculus model on the translated graph](hyp:M), [a full assignment](hyp:u)
and [a vertex](hyp:v), [the kernel factor at the vertex is the kernel's probability of the
vertex's value given its parents' values](goal). -/
theorem kfac_fullEquiv (M : G.toPearlDAG.CausalModel α) (u : ∀ n, α n) (v : N) :
    PearlDoCalculus.kfac M Finset.univ (fullEquiv u) v = M.kernel v (fun w => u w.1) (u v) := by
  unfold PearlDoCalculus.kfac
  rw [dif_pos ⟨Finset.mem_univ v, Finset.subset_univ _⟩]
  rfl

omit [∀ n, DecidableEq (α n)] in
/-- **The observed marginal of a PearlDoCalculus model as a sum over latent values.** For [a
PearlDoCalculus model on the translated graph](hyp:M) and [values of the observed
variables](hyp:a), [the marginal probability of those values is the sum, over values of the
variables with latent random copies, of the product of their kernel probabilities and, over
observed variables, the kernel probability of the observed value given the parent
values](goal). -/
theorem marginal_obs_eq_sum_lat (M : G.toPearlDAG.CausalModel α) (a : ∀ n : ObsIdx G, α n.1) :
    M.marginal G.pearlLatentsᶜ (toPearlObs G a) =
      ∑ uL : (∀ m : LatIdx G, α m.1),
        (∏ m, M.kernel m.1 (latentNoParents G m.2) (uL m)) *
          ∏ n : ObsIdx G, M.kernel n.1 (paOf G a uL n.1) (a n) := by
  classical
  rw [marginal_apply_eq_sum, ← (fullEquiv (α := α)).sum_comp,
    ← (Equiv.piEquivPiSubtypeProd (fun n => SWIGNode.random n ∈ G.unobserved) α).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun uL _ => ?_
  set R := {i : N // ¬ SWIGNode.random i ∈ G.unobserved}
  -- the factor of a non-latent variable, with the observed ones pinned to their values
  set h : ∀ v : R, α v.1 → ℝ≥0∞ := fun v b =>
    if hv : SWIGNode.random v.1 ∈ G.observed then
      (if b = a ⟨v.1, hv⟩ then M.kernel v.1 (paOf G a uL v.1) b else 0)
    else M.kernel v.1 (noPar G hv) b with hh
  have hpt : ∀ uR : ∀ v : R, α v.1,
      (if (fullEquiv ((Equiv.piEquivPiSubtypeProd
            (fun n => SWIGNode.random n ∈ G.unobserved) α).symm (uL, uR))).restrict
            (Finset.subset_univ G.pearlLatentsᶜ) = toPearlObs G a then
        ∏ v, PearlDoCalculus.kfac M Finset.univ (fullEquiv ((Equiv.piEquivPiSubtypeProd
            (fun n => SWIGNode.random n ∈ G.unobserved) α).symm (uL, uR))) v
      else 0) =
      (∏ m, M.kernel m.1 (latentNoParents G m.2) (uL m)) * ∏ v : R, h v (uR v) := by
    intro uR
    set u := (Equiv.piEquivPiSubtypeProd (fun n => SWIGNode.random n ∈ G.unobserved) α).symm
      (uL, uR) with hu
    have huL : ∀ m : LatIdx G, u m.1 = uL m := fun m => dif_pos m.2
    have huR : ∀ v : R, u v.1 = uR v := fun v => dif_neg v.2
    have hpin : (fullEquiv u).restrict (Finset.subset_univ G.pearlLatentsᶜ) = toPearlObs G a ↔
        ∀ n : ObsIdx G, uR ⟨n.1, not_unobserved_of_observed G n.2⟩ = a n := by
      rw [restrict_eq_iff]
      constructor
      · intro hp n
        rw [← huR]
        exact hp n.1 (Finset.mem_compl.mpr ((G.mem_pearlLatents).not.mpr (not_not.mpr n.2)))
      · intro hp v hv
        have hvo := not_not.mp ((G.mem_pearlLatents).not.mp (Finset.mem_compl.mp hv))
        exact (huR ⟨v, not_unobserved_of_observed G hvo⟩).trans (hp ⟨v, hvo⟩)
    simp only [kfac_fullEquiv]
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun n => SWIGNode.random n ∈ G.unobserved)]
    have hL : ∏ m : LatIdx G, M.kernel m.1 (fun w => u w.1) (u m.1) =
        ∏ m, M.kernel m.1 (latentNoParents G m.2) (uL m) := by
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [huL m, (subsingleton_pVals G (not_observed_of_unobserved G m.2)).elim
        (fun w => u w.1) (latentNoParents G m.2)]
    rw [hL]
    by_cases hp : ∀ n : ObsIdx G, uR ⟨n.1, not_unobserved_of_observed G n.2⟩ = a n
    · rw [if_pos (hpin.mpr hp)]
      congr 1
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases hv : SWIGNode.random v.1 ∈ G.observed
      · have hva : uR v = a ⟨v.1, hv⟩ := hp ⟨v.1, hv⟩
        have hpa : (fun w : {w // w ∈ G.toPearlDAG.parents v.1} => u w.1) =
            paOf G a uL v.1 := by
          funext w
          unfold paOf
          split_ifs with hw
          · exact huL ⟨w.1, hw⟩
          · exact (huR ⟨w.1, hw⟩).trans (hp ⟨w.1, observed_of_parent G w.2 hw⟩)
        simp only [hh]
        rw [dif_pos hv, if_pos hva, huR v, hpa, hva]
      · simp only [hh]
        rw [dif_neg hv, huR v, (subsingleton_pVals G hv).elim (fun w => u w.1) (noPar G hv)]
    · rw [if_neg (fun h' => hp (hpin.mp h'))]
      push Not at hp
      obtain ⟨n, hn⟩ := hp
      have hzero : ∏ v : R, h v (uR v) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨n.1, not_unobserved_of_observed G n.2⟩)
          (by simp only [hh]; rw [dif_pos n.2, if_neg hn])
      rw [hzero, mul_zero]
  rw [Finset.sum_congr rfl fun uR _ => hpt uR, ← Finset.mul_sum, ← Fintype.prod_sum]
  congr 1
  have hsum : ∀ v : R, ∑ b, h v b =
      if hv : SWIGNode.random v.1 ∈ G.observed then
        M.kernel v.1 (paOf G a uL v.1) (a ⟨v.1, hv⟩) else 1 := by
    intro v
    by_cases hv : SWIGNode.random v.1 ∈ G.observed
    · simp only [hh, dif_pos hv]
      rw [Finset.sum_ite_eq']
      simp
    · simp only [hh, dif_neg hv]
      exact pmf_sum_eq_one _
  rw [Finset.prod_congr rfl fun v _ => hsum v]
  refine (Fintype.prod_of_injective
    (fun n : ObsIdx G => (⟨n.1, not_unobserved_of_observed G n.2⟩ : R))
    (fun n₁ n₂ h' => Subtype.ext (congrArg (fun v : R => v.1) h')) _ _ (fun v hv => ?_)
    (fun n => by rw [dif_pos n.2])).symm
  rw [dif_neg]
  intro hvo
  exact hv ⟨⟨v.1, hvo⟩, rfl⟩

/-- **Observational transfer.** For [the response model](hyp:G,hlat,hG,M), [a fixed-value
assignment](hyp:s) and [an assignment of its observed nodes](hyp:x), [the observational
probability of the assignment equals the PearlDoCalculus model's marginal probability, on the
observed vertices, of the values it assigns](goal). -/
theorem respSCM_obsKernel_singleton (hG : G.isStandard) (M : G.toPearlDAG.CausalModel α)
    (s : ValuesOn G.fixed (swigΩ (RespΩ G hlat α)))
    (x : ValuesOn G.observed (swigΩ (RespΩ G hlat α))) :
    (respSCM G hlat hG M).obsKernel s {x} =
      M.marginal G.pearlLatentsᶜ (toPearlObs G (xFst G hlat x)) :=
  (respSCM_obsKernel_singleton_eq_sum_lat G hlat hG M s x).trans
    (marginal_obs_eq_sum_lat G M (xFst G hlat x)).symm

/-- **Positivity transfers.** For [the response model](hyp:G,hlat,hG,M) of [a PearlDoCalculus
model whose observed marginal is positive at every point](hyp:hpos), [the response model has
positive observational point mass](goal). -/
theorem respSCM_discretePositive (hG : G.isStandard) (M : G.toPearlDAG.CausalModel α)
    (hpos : ∀ a, M.marginal G.pearlLatentsᶜ a ≠ 0) :
    DiscreteID.DiscretePositive (respSCM G hlat hG M) := by
  intro s x
  unfold DiscreteID.singletonMass
  exact (respSCM_obsKernel_singleton G hlat hG M s x).trans_ne (hpos _)

/-- **Observational equivalence transfers.** For [a standard graph](hyp:hG) and [two
PearlDoCalculus models on the translated graph with the same observed marginal](hyp:M₁,M₂,h),
[their response models are observationally equivalent](goal). -/
theorem respSCM_obsEquiv (hG : G.isStandard) (M₁ M₂ : G.toPearlDAG.CausalModel α)
    (h : M₁.marginal G.pearlLatentsᶜ = M₂.marginal G.pearlLatentsᶜ) :
    obsEquiv (respSCM G hlat hG M₁) (respSCM G hlat hG M₂) := by
  have hk : (respSCM G hlat hG M₁).obsKernel = (respSCM G hlat hG M₂).obsKernel := by
    ext s : 1
    rw [MeasureTheory.Measure.ext_iff_singleton]
    intro x
    exact (respSCM_obsKernel_singleton G hlat hG M₁ s x).trans
      ((congrArg (fun q : PMF _ => q (toPearlObs G (xFst G hlat x))) h).trans
        (respSCM_obsKernel_singleton G hlat hG M₂ s x).symm)
  exact heq_of_eq hk

end Transfer

end Causalean.SCM.ID.Completeness
