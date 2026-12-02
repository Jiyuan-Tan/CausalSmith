/-
Copyright (c) 2026 Johan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan, Claude
-/

module

public import Causalean.SCM.ID.Density.FiniteReference
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlGraph
public import Causalean.SCM.Model.SCM
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PearlDoCalculus.CausalModel

/-! # A PearlDoCalculus model as a structural causal model, through response functions

In PearlDoCalculus every vertex has a kernel, so an observed vertex may be random given its
parents. In a Causalean structural causal model an observed node is a deterministic function
of its parents, and all randomness lives in the latent roots. This file turns a
PearlDoCalculus model `M` on the translated graph `G.toPearlDAG` of a standard SWIG graph `G`
into a Causalean model on `G` itself (`respSCM`), when every observed node of `G` has a latent
parent (`hlat`).

**How.** Each observed variable `n` picks one latent parent `latPar n`. The value of a base
variable `m` is a pair (`RespΩ`): its value in `M`, and one response function for each
observed variable that picked `m` (`RespFns`), mapping the values of that variable's parents
to a value of the variable. The structural function of an observed `n` applies the response
function it finds in its latent parent to the first components of its parents
(`respStructFun`); the response part of an observed node is trivial (`respFnsObs`). The law of
a latent `m` (`respLatentPMF`) draws the first component from `M`'s kernel at `m` and each
response function from the product, over parent values, of `M`'s kernel at that parent value
(`respWeight`, which sums to one by `respWeight_sum`). The graph is not changed, and every
value type is finite with the discrete σ-algebra.

## Main results

* `latPar`, `latPar_spec`
* `RespFns`, `RespΩ`, `respFnsObs`, `subsingleton_respFns`
* `respStructFun`, `respWeight`, `respWeight_sum`, `respLatentPMF`, `respLatentDist`
* `respSCM`, `respSCM_toSWIGGraph`, `respSCM_latentDist_singleton`
-/

@[expose] public section

noncomputable section

open Causalean.Graph

namespace Causalean.SCM.ID.Completeness

open scoped ENNReal BigOperators

universe u v

variable {N : Type u} [DecidableEq N] [Fintype N]

section Defs

variable (G : SWIGGraph N)
  (hlat : ∀ w ∈ G.observed, ∃ ℓ ∈ G.unobserved, G.dag.edge ℓ w)

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat) and
[a base variable](hyp:n), [the chosen latent parent](goal) of the variable is a base variable
whose random copy is a latent parent of the variable's random copy, when that copy is
observed; otherwise it is the variable itself. -/
noncomputable def latPar (n : N) : N :=
  if h : SWIGNode.random n ∈ G.observed then
    Classical.choose (G.unobserved_is_random _ (Classical.choose_spec (hlat _ h)).1)
  else n

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat) and
[a base variable whose random copy is observed](hyp:h), [the random copy of its chosen latent
parent is latent and has an edge into the random copy of the variable](goal). -/
theorem latPar_spec {n : N} (h : SWIGNode.random n ∈ G.observed) :
    SWIGNode.random (latPar G hlat n) ∈ G.unobserved ∧
      G.dag.edge (SWIGNode.random (latPar G hlat n)) (SWIGNode.random n) := by
  unfold latPar
  rw [dif_pos h]
  have hu := Classical.choose_spec (hlat _ h)
  have hm := Classical.choose_spec (G.unobserved_is_random _ hu.1)
  rw [← hm]
  exact hu

/-- For [a SWIG graph](hyp:G), [value types](hyp:α) and [a base variable](hyp:n), [the parent
values](goal) of the variable assign a value to each of its parents in the translated
graph. -/
abbrev PVals (α : N → Type v) (n : N) : Type (max u v) :=
  ∀ w : {w // w ∈ G.toPearlDAG.parents n}, α w.1

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat),
[value types](hyp:α) and [a base variable](hyp:n), [the response functions carried by the
variable](goal) are one function from parent values to values for each observed variable
that chose it as latent parent. -/
abbrev RespFns (α : N → Type v) (n : N) : Type (max u v) :=
  ∀ w : {w : N // SWIGNode.random w ∈ G.observed ∧ latPar G hlat w = n},
    PVals G α w.1 → α w.1

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat),
[value types](hyp:α) and [a base variable](hyp:n), [the response-function value type](goal)
pairs a value of the variable with the response functions it carries. -/
def RespΩ (α : N → Type v) (n : N) : Type (max u v) :=
  α n × RespFns G hlat α n

variable (α : N → Type v)

/-- [The response-function value type of a variable](hyp:G,hlat,α,n) carries [the discrete
σ-algebra](goal). -/
instance instMeasurableSpaceRespΩ (n : N) : MeasurableSpace (RespΩ G hlat α n) := ⊤

/-- [The response-function value type of a variable](hyp:G,hlat,α,n) [has measurable
singletons](goal). -/
instance instMeasurableSingletonClassRespΩ (n : N) :
    MeasurableSingletonClass (RespΩ G hlat α n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- [The response-function value type of a variable, over finite value types](hyp:G,hlat,α,n)
[is finite](goal). -/
instance instFintypeRespΩ [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)] (n : N) :
    Fintype (RespΩ G hlat α n) :=
  inferInstanceAs (Fintype (α n × RespFns G hlat α n))

/-- [The response-function value type of a variable, over nonempty value types](hyp:G,hlat,α,n)
[is nonempty](goal). -/
instance instNonemptyRespΩ [∀ n, Nonempty (α n)] (n : N) : Nonempty (RespΩ G hlat α n) :=
  inferInstanceAs (Nonempty (α n × RespFns G hlat α n))

variable {α}

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat),
[a base variable whose random copy is observed](hyp:n,hn) [is not the latent parent chosen
by](goal) [any observed variable](hyp:w,hw). -/
theorem not_latPar_eq_of_observed {n w : N} (hn : SWIGNode.random n ∈ G.observed)
    (hw : SWIGNode.random w ∈ G.observed) : latPar G hlat w ≠ n := by
  intro h
  have hu := (latPar_spec G hlat hw).1
  rw [h] at hu
  exact Finset.disjoint_left.mp G.obs_unobs_disjoint hn hu

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat) and
[a base variable whose random copy is observed](hyp:hn), [the response functions it carries
are the trivial family on an empty index](goal). -/
def respFnsObs {n : N} (hn : SWIGNode.random n ∈ G.observed) : RespFns G hlat α n :=
  fun w => False.elim (not_latPar_eq_of_observed G hlat hn w.2.1 w.2.2)

/-- The response functions carried by a variable whose random copy is observed form a
one-point type. -/
theorem subsingleton_respFns {n : N} (hn : SWIGNode.random n ∈ G.observed) :
    Subsingleton (RespFns G hlat α n) :=
  ⟨fun _ _ => funext fun w => False.elim (not_latPar_eq_of_observed G hlat hn w.2.1 w.2.2)⟩

/-- For [a SWIG graph](hyp:G) and [two base variables](hyp:n,w), [the random copy of the second
is a parent of the random copy of the first exactly when the second is a parent of the first
in the translated graph](goal). -/
theorem random_mem_parents_iff {n w : N} :
    SWIGNode.random w ∈ G.dag.parents (SWIGNode.random n) ↔ w ∈ G.toPearlDAG.parents n := by
  rw [G.dag.mem_parents, PearlDoCalculus.DAG.mem_parents]
  rfl

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat),
[the structural function](goal) of an observed random copy applies the response function that
the variable finds in its chosen latent parent to the first components of its parents' values;
its response part is trivial. -/
noncomputable def respStructFun : ∀ w : {w // w ∈ G.observed},
    (∀ p : {p // p ∈ G.dag.parents w.val}, swigΩ (RespΩ G hlat α) p.val) →
      swigΩ (RespΩ G hlat α) w.val
  | ⟨SWIGNode.random n, hn⟩, ξ =>
      let lv : RespΩ G hlat α (latPar G hlat n) :=
        ξ ⟨SWIGNode.random (latPar G hlat n), G.dag.mem_parents.mpr (latPar_spec G hlat hn).2⟩
      let pa : PVals G α n := fun w =>
        (show RespΩ G hlat α w.1 from
          ξ ⟨SWIGNode.random w.1, (random_mem_parents_iff G).mpr w.2⟩).1
      ((show α (latPar G hlat n) × RespFns G hlat α (latPar G hlat n) from lv).2
          ⟨n, hn, rfl⟩ pa,
        respFnsObs G hlat hn)
  | ⟨SWIGNode.fixed _, hn⟩, _ =>
      False.elim (by obtain ⟨m, hm⟩ := G.observed_is_random _ hn; cases hm)

/-- For [a SWIG graph](hyp:G) and [a base variable whose random copy is latent](hyp:hm),
[the variable has no parents in the translated graph](goal). -/
theorem toPearlDAG_parents_eq_empty {m : N} (hm : SWIGNode.random m ∈ G.unobserved) :
    G.toPearlDAG.parents m = ∅ := by
  ext w
  rw [← random_mem_parents_iff G, G.unobs_are_roots _ hm]
  simp

/-- For [a SWIG graph](hyp:G), [value types](hyp:α) and [a base variable whose random copy is
latent](hyp:hm), [the parent values of the variable](goal) are the empty assignment. -/
def latentNoParents {m : N} (hm : SWIGNode.random m ∈ G.unobserved) : PVals G α m :=
  fun w => False.elim (by
    have h : ∀ x, x ∈ G.toPearlDAG.parents m → False := by
      rw [toPearlDAG_parents_eq_empty G hm]
      exact fun x hx => Finset.notMem_empty x hx
    exact h w.1 w.2)

variable [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)]

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat),
[value types](hyp:α) and [a base variable](hyp:n), [a response-function value is the same as a
pair](goal) of a value of the variable and the response functions it carries. -/
def respEquiv (n : N) : RespΩ G hlat α n ≃ α n × RespFns G hlat α n where
  toFun ω := ω
  invFun p := p
  left_inv _ := rfl
  right_inv _ := rfl

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat),
[a PearlDoCalculus model on the translated graph](hyp:M), [a base variable whose random copy is
latent](hyp:hm), [a value of the variable](hyp:a) and [response functions](hyp:r), [the
weight of the pair](goal) is the model's probability of the value at the variable, times, for
each observed variable that chose it and each parent value, the model's probability of the
response at that parent value. -/
def respWeightPair (M : G.toPearlDAG.CausalModel α) {m : N}
    (hm : SWIGNode.random m ∈ G.unobserved) (a : α m) (r : RespFns G hlat α m) : ℝ≥0∞ :=
  M.kernel m (latentNoParents G hm) a *
    ∏ w : {w : N // SWIGNode.random w ∈ G.observed ∧ latPar G hlat w = m},
      ∏ p : PVals G α w.1, M.kernel w.1 p (r w p)

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat),
[a PearlDoCalculus model on the translated graph](hyp:M), [a base variable whose random copy is
latent](hyp:hm) and [a response-function value of it](hyp:ω), [the weight of the value](goal)
is the weight of its pair of components. -/
def respWeight (M : G.toPearlDAG.CausalModel α) {m : N}
    (hm : SWIGNode.random m ∈ G.unobserved) (ω : RespΩ G hlat α m) : ℝ≥0∞ :=
  respWeightPair G hlat M hm (respEquiv G hlat m ω).1 (respEquiv G hlat m ω).2

/-- For [a finite type](hyp:β) carrying [a probability mass function](hyp:q), [its point
probabilities sum to one](goal). -/
theorem pmf_sum_eq_one {β : Type*} [Fintype β] (q : PMF β) : ∑ b, q b = 1 := by
  have h := q.tsum_coe
  rwa [tsum_fintype] at h

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat),
[a PearlDoCalculus model on the translated graph](hyp:M) and [a base variable whose random copy
is latent](hyp:hm), [the weights of its response-function values sum to one](goal). -/
theorem respWeight_sum (M : G.toPearlDAG.CausalModel α) {m : N}
    (hm : SWIGNode.random m ∈ G.unobserved) :
    ∑ ω : RespΩ G hlat α m, respWeight G hlat M hm ω = 1 := by
  classical
  rw [show ∑ ω : RespΩ G hlat α m, respWeight G hlat M hm ω =
      ∑ p : α m × RespFns G hlat α m, respWeightPair G hlat M hm p.1 p.2 from
    Fintype.sum_equiv (respEquiv G hlat m) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [respWeightPair]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, pmf_sum_eq_one, one_mul]
  have hout := (Fintype.prod_sum
    (fun (w : {w : N // SWIGNode.random w ∈ G.observed ∧ latPar G hlat w = m})
      (r : PVals G α w.1 → α w.1) => ∏ p, M.kernel w.1 p (r p))).symm
  beta_reduce at hout
  rw [hout]
  refine Finset.prod_eq_one fun w _ => ?_
  have hin := (Fintype.prod_sum (fun (p : PVals G α w.1) (a : α w.1) => M.kernel w.1 p a)).symm
  beta_reduce at hin
  rw [hin]
  exact Finset.prod_eq_one fun p _ => pmf_sum_eq_one _

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat),
[a PearlDoCalculus model on the translated graph](hyp:M) and [a base variable whose random copy
is latent](hyp:hm), [the latent law](goal) of the variable is the probability mass function
given by the response weights. -/
noncomputable def respLatentPMF (M : G.toPearlDAG.CausalModel α) {m : N}
    (hm : SWIGNode.random m ∈ G.unobserved) : PMF (RespΩ G hlat α m) :=
  PMF.ofFintype (respWeight G hlat M hm) (respWeight_sum G hlat M hm)

/-- For [a SWIG graph](hyp:G) in which [every observed node has a latent parent](hyp:hlat) and
[a PearlDoCalculus model on the translated graph](hyp:M), [the latent law](goal) of a latent
random copy is the measure of its response-weight probability mass function. -/
noncomputable def respLatentDist (M : G.toPearlDAG.CausalModel α) :
    ∀ w : {w // w ∈ G.unobserved}, MeasureTheory.Measure (swigΩ (RespΩ G hlat α) w.val)
  | ⟨SWIGNode.random m, hm⟩ => (respLatentPMF G hlat M hm).toMeasure
  | ⟨SWIGNode.fixed _, hm⟩ =>
      False.elim (by obtain ⟨k, hk⟩ := G.unobserved_is_random _ hm; cases hk)

/-- [Each latent law of the response model](hyp:G,hlat,M) [is a probability measure](goal). -/
theorem respLatentDist_isProbability (M : G.toPearlDAG.CausalModel α) :
    ∀ w : {w // w ∈ G.unobserved},
      MeasureTheory.IsProbabilityMeasure (respLatentDist G hlat M w)
  | ⟨SWIGNode.random m, hm⟩ => by
      change MeasureTheory.IsProbabilityMeasure (respLatentPMF G hlat M hm).toMeasure
      infer_instance
  | ⟨SWIGNode.fixed _, hm⟩ =>
      False.elim (by obtain ⟨k, hk⟩ := G.unobserved_is_random _ hm; cases hk)

/-- **A PearlDoCalculus model as a structural causal model.** For [a standard SWIG
graph](hyp:G,hG) in which [every observed node has a latent parent](hyp:hlat) and [a
PearlDoCalculus model on its translation with finite value types](hyp:M), [the response
model](goal) is the structural causal model on the same graph whose observed nodes apply the
response functions drawn by their chosen latent parents, and whose latent laws are the response
weights. -/
noncomputable def respSCM (hG : G.isStandard) (M : G.toPearlDAG.CausalModel α) :
    Causalean.SCM N (RespΩ G hlat α) :=
  { G with
    edgeTypes := Causalean.EdgeTypeAssignment.allNonparametric G.dag
    iota_valueSpace := fun s => False.elim (by
      have h : ∀ x, x ∈ G.fixed → False := by
        rw [show G.fixed = ∅ from hG]
        exact fun x hx => Finset.notMem_empty x hx
      exact h s.1 s.2)
    structFun := respStructFun G hlat
    structFun_measurable := fun _ => measurable_of_finite _
    latentDist := respLatentDist G hlat M
    isProbability_latent := respLatentDist_isProbability G hlat M }

/-- [The response model](hyp:G,hlat,hG,M) [has the given SWIG graph](goal). -/
@[simp] theorem respSCM_toSWIGGraph (hG : G.isStandard) (M : G.toPearlDAG.CausalModel α) :
    (respSCM G hlat hG M).toSWIGGraph = G :=
  rfl

/-- [The response model](hyp:G,hlat,hG,M) [is standard](goal). -/
theorem respSCM_isStandard (hG : G.isStandard) (M : G.toPearlDAG.CausalModel α) :
    (respSCM G hlat hG M).isStandard :=
  hG

/-- For [the response model](hyp:G,hlat,hG,M), [a base variable whose random copy is
latent](hyp:hm) and [a response-function value of it](hyp:ω), [the latent probability of the
value is its response weight](goal). -/
theorem respSCM_latentDist_singleton (hG : G.isStandard) (M : G.toPearlDAG.CausalModel α)
    {m : N} (hm : SWIGNode.random m ∈ G.unobserved) (ω : RespΩ G hlat α m) :
    (respSCM G hlat hG M).latentDist ⟨SWIGNode.random m, hm⟩ ({ω} : Set (RespΩ G hlat α m)) =
      respWeight G hlat M hm ω := by
  change (respLatentPMF G hlat M hm).toMeasure {ω} = _
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSpace.measurableSet_top)]
  rfl

end Defs

end Causalean.SCM.ID.Completeness
