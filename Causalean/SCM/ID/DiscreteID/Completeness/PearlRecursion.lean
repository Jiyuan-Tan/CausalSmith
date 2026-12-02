/-
Copyright (c) 2026 Johan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan, Claude
-/

module

public import Causalean.SCM.ID.DiscreteID.Checker
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlComponent

/-! # The IDENTIFY recursions agree

Causalean's executable checker runs Tian's IDENTIFY as `cFactorReachableRecB G fuel T C`,
on sets of observed nodes. PearlDoCalculus runs it as `IdAlgo.identifyN G U fuel T C`, on
vertex sets with latents. This file proves that, on a standard graph, the two return the
same answer at every fuel when PearlDoCalculus is given the lifts of `T` and `C`
(`cFactorReachableRecB_eq_identifyN`).

**Why the steps match.** Both recursions keep the target `C` fixed and replace `T` at each
step.

1. *Ancestor step.* Causalean's `inducedAncestral G T C` lifts to PearlDoCalculus's
   `ancIn` on the lifts (`ancIn_pearlLift`). Lifts of observed sets are equal exactly when
   the sets are (`pearlLift_inj`), so the two tests "the ancestors are `C`" and "the
   ancestors are `T`" give the same answers.
2. *Component step.* Causalean searches the c-components of the graph induced on
   `A = inducedAncestral G T C` for one that contains `C`. PearlDoCalculus takes the latent
   closure of `C` inside `A`. When every node of `C` is bidirected-reachable from one of
   them, `c₀`, inside the graph induced on `C`, the only candidate is the c-component `K`
   of `c₀` in the graph induced on `A`, and the latent closure is its lift
   (`ccIn_pearlLift`). The connectivity of `C` survives the passage to `A`
   (`induce_bidirectedReachable_mono`), so the induction continues on `(K, C)`.

Causalean's checker also tests that `C` is nonempty and inside `T`; both hold throughout.

## Main results

* `inducedAncestral_subset`, `subset_inducedAncestral`
* `cFactorReachableRecB_eq_identifyN`
-/

public section

namespace Causalean.SCM.ID.Completeness

open Causalean.Graph IdAlgo

variable {N : Type*} [DecidableEq N] [Fintype N]

/-- For [a single-world intervention graph](hyp:G) and [two node sets](hyp:T,C),
[Causalean's induced ancestral set lies in the first set](goal). -/
theorem inducedAncestral_subset (G : SWIGGraph N) (T C : Finset (SWIGNode N)) :
    inducedAncestral G T C ⊆ T :=
  fun _ hv => (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).1

/-- For [a single-world intervention graph](hyp:G), [a set of observed nodes](hyp:T,hT)
and [a subset of it](hyp:C,hCT), [the subset lies in Causalean's induced ancestral
set](goal). -/
theorem subset_inducedAncestral (G : SWIGGraph N) {T C : Finset (SWIGNode N)}
    (hT : T ⊆ G.observed) (hCT : C ⊆ T) : C ⊆ inducedAncestral G T C :=
  fun _ hv => Finset.mem_inter.mpr
    ⟨Finset.mem_union_left _ hv, Finset.mem_inter.mpr ⟨hCT hv, hT (hCT hv)⟩⟩

/-- **The IDENTIFY recursions agree.** For [a standard single-world intervention
graph](hyp:G,hG) and [a fuel amount](hyp:n), whenever [a containing set of observed
nodes](hyp:T,hT) has [a target subset](hyp:C,hCT) with [a node](hyp:c₀,hc₀) from which
[every target node is bidirected-reachable in the graph induced on the target](hyp:hconn),
[Causalean's fuel-bounded IDENTIFY check on the two sets gives the same answer as
PearlDoCalculus's IDENTIFY on their lifts with the same fuel](goal). -/
theorem cFactorReachableRecB_eq_identifyN (G : SWIGGraph N) (hG : G.isStandard) (n : ℕ) :
    ∀ {T C : Finset (SWIGNode N)}, T ⊆ G.observed → C ⊆ T → ∀ {c₀ : SWIGNode N}, c₀ ∈ C →
      (∀ c ∈ C, (G.induce C).bidirectedReachable c₀ c) →
      cFactorReachableRecB G n T C =
        identifyN G.toPearlDAG G.pearlLatents n (G.pearlLift T) (G.pearlLift C) := by
  induction n with
  | zero =>
    intro T C _ _ _ _ _
    simp [cFactorReachableRecB, identifyN]
  | succ n ih =>
    intro T C hT hCT c₀ hc₀ hconn
    have hC : C ⊆ G.observed := hCT.trans hT
    have hAo : inducedAncestral G T C ⊆ G.observed :=
      (inducedAncestral_subset G T C).trans hT
    have hCA : C ⊆ inducedAncestral G T C := subset_inducedAncestral G hT hCT
    have hanc : ancIn G.toPearlDAG (G.pearlLift T) (G.pearlLift C) =
        G.pearlLift (inducedAncestral G T C) := G.ancIn_pearlLift hG hT hCT
    have hconnA : ∀ c ∈ C, (G.induce (inducedAncestral G T C)).bidirectedReachable c₀ c :=
      fun c hc => G.induce_bidirectedReachable_mono hG hAo hCA (hconn c hc)
    have hc₀A : c₀ ∈ (G.induce (inducedAncestral G T C)).observed :=
      Finset.mem_inter.mpr ⟨hCA hc₀, hC hc₀⟩
    have hKmem : (G.induce (inducedAncestral G T C)).cComponentOf c₀ ∈
        (G.induce (inducedAncestral G T C)).cComponentSet :=
      Finset.mem_image.mpr ⟨c₀, hc₀A, rfl⟩
    have hCK : C ⊆ (G.induce (inducedAncestral G T C)).cComponentOf c₀ := fun c hc =>
      ((G.induce _).mem_cComponentOf_iff_reachable hc₀A).mpr (hconnA c hc)
    have hKo : (G.induce (inducedAncestral G T C)).cComponentOf c₀ ⊆ G.observed :=
      fun v hv => (Finset.mem_inter.mp ((G.induce _).cComponentOf_subset_observed c₀ hv)).2
    have hcc : ccIn G.toPearlDAG G.pearlLatents (G.pearlLift (inducedAncestral G T C))
        (G.pearlLift C) = G.pearlLift ((G.induce (inducedAncestral G T C)).cComponentOf c₀) :=
      G.ccIn_pearlLift hG hAo hCA hc₀ hconnA
    have hex : (∃ C' ∈ (G.induce (inducedAncestral G T C)).cComponentSet,
          C ⊆ C' ∧ cFactorReachableRecB G n C' C = true) ↔
        cFactorReachableRecB G n ((G.induce (inducedAncestral G T C)).cComponentOf c₀) C =
          true := by
      constructor
      · rintro ⟨C', hC', hCC', h⟩
        rwa [(G.induce _).cComponentOf_eq_of_mem_cComponentSet hC' (hCC' hc₀)]
      · intro h
        exact ⟨_, hKmem, hCK, h⟩
    simp only [cFactorReachableRecB, identifyN]
    rw [hanc, decide_eq_true (show C.Nonempty from ⟨c₀, hc₀⟩), decide_eq_true hCT,
      Bool.true_and, Bool.true_and]
    by_cases h1 : inducedAncestral G T C = C
    · rw [if_pos h1, if_pos ((G.pearlLift_inj hAo hC).mpr h1)]
    · rw [if_neg h1, if_neg (fun h => h1 ((G.pearlLift_inj hAo hC).mp h))]
      by_cases h2 : inducedAncestral G T C = T
      · rw [if_pos h2, if_pos ((G.pearlLift_inj hAo hT).mpr h2)]
      · rw [if_neg h2, if_neg (fun h => h2 ((G.pearlLift_inj hAo hT).mp h)), hcc,
          ← ih hKo hCK hc₀ hconn, Bool.eq_iff_iff, decide_eq_true_iff]
        exact hex

end Causalean.SCM.ID.Completeness
