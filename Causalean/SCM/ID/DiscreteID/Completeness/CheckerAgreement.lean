/-
Copyright (c) 2026 Johan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan, Claude
-/

module

public import PearlDoCalculus.Hedge.Complete
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlRecursion
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlSplit

/-! # Causalean's ID checker agrees with PearlDoCalculus's

On a standard SWIG graph, with a valid intervention `X`, an observed outcome `Y` disjoint
from `X`, and fuel at least the number of base variables plus one, Causalean's executable
checker `idAlgorithm` returns exactly what PearlDoCalculus's `IdAlgo.idCheck` returns on
the translated graph (`idAlgorithm_eq_idCheck`). The translation is `SWIGGraph.toPearlDAG`
with latent set `SWIGGraph.pearlLatents`, and the outcome becomes its random index set.

**How the pieces fit.** `idAlgorithm` takes every c-component `S` of the split graph
induced on the ancestral set of `Y`, and asks for a c-component `C ⊇ S` of the whole graph
from which IDENTIFY reaches `S`. `idCheck` takes every observed `y ∉ X` among the ancestors
of `Y` in `G_{X̄}` and runs IDENTIFY on its block from the block's latent closure in the
whole graph. For each such `y`:

1. the c-component `S` of `y` in the split graph is its c-component `K` in the graph
   induced on the observed ancestors (`splitMono_induce_cComponentOf_eq`), and the block
   of `y` is the lift of `K` (`ccIn_cutIn_eq_pearlLift`);
2. the only candidate `C` is the c-component `T` of `y` in the whole graph, whose lift is
   the latent closure of the lift of `K` (`ccIn_univ_pearlLift`);
3. the two IDENTIFY runs agree at the same fuel (`cFactorReachableRecB_eq_identifyN`),
   because `K` is connected inside the graph it induces
   (`induce_bidirectedReachable_cComponentOf`);
4. PearlDoCalculus's run at fuel `|N| + 1` is `identifyTop`, and any larger fuel gives the
   same answer (`identifyN_ccIn_univ_eq_identifyTop`).

The observed `y ∉ X` among the ancestors are the random-copy indices of the observed nodes
of the split ancestral set (`mem_ancestralSet_splitMono_random_iff`).

**Identifiability.** With `Hedge.idCheck_iff` this gives
`idAlgorithm_eq_true_iff_identifiable`: `idAlgorithm` says yes exactly when the effect is
identifiable, in PearlDoCalculus's sense on the translated graph, for every choice of
nonempty value types. Turning this into a statement about Causalean's own
`IdentifiableUnder` is the next phase.

## Main results

* `exists_cFactorReachableRecB_iff_identifyTop`
* `idAlgorithm_eq_idCheck`
* `idAlgorithm_eq_true_iff_identifiable`
-/

public section

namespace Causalean.SCM.ID.Completeness

open Causalean.Graph IdAlgo

variable {N : Type*} [DecidableEq N] [Fintype N]

/-- **One district.** For [a standard single-world intervention graph](hyp:G,hG), [a fuel
amount](hyp:fuel) [at least the number of base variables plus one](hyp:hfuel), [a set of
observed nodes](hyp:A,hA) and [a base variable whose random copy lies in it](hyp:y,hy),
[Causalean's district test for the c-component of that node in the graph induced on the set,
which asks for a c-component of the whole graph containing it from which the fuel-bounded
IDENTIFY check succeeds, holds exactly when PearlDoCalculus's top-level IDENTIFY succeeds on
the lift of that c-component](goal). -/
theorem exists_cFactorReachableRecB_iff_identifyTop (G : SWIGGraph N) (hG : G.isStandard)
    (fuel : ℕ) (hfuel : Fintype.card N + 1 ≤ fuel) {A : Finset (SWIGNode N)}
    (hA : A ⊆ G.observed) {y : N} (hy : SWIGNode.random y ∈ A) :
    (∃ C ∈ G.cComponentSet, (G.induce A).cComponentOf (SWIGNode.random y) ⊆ C ∧
        cFactorReachableRecB G fuel C ((G.induce A).cComponentOf (SWIGNode.random y)) =
          true) ↔
      identifyTop G.toPearlDAG G.pearlLatents
        (G.pearlLift ((G.induce A).cComponentOf (SWIGNode.random y))) = true := by
  have hyo : SWIGNode.random y ∈ G.observed := hA hy
  have hyAi : SWIGNode.random y ∈ (G.induce A).observed := Finset.mem_inter.mpr ⟨hy, hyo⟩
  have hreachA : ∀ c ∈ (G.induce A).cComponentOf (SWIGNode.random y),
      (G.induce A).bidirectedReachable (SWIGNode.random y) c := fun c hc =>
    ((G.induce A).mem_cComponentOf_iff_reachable hyAi).mp hc
  have hKo : (G.induce A).cComponentOf (SWIGNode.random y) ⊆ G.observed := fun v hv =>
    (Finset.mem_inter.mp ((G.induce A).cComponentOf_subset_observed _ hv)).2
  have hyK : SWIGNode.random y ∈ (G.induce A).cComponentOf (SWIGNode.random y) :=
    (G.induce A).mem_cComponentOf_self hyAi
  have hconnK : ∀ c ∈ (G.induce A).cComponentOf (SWIGNode.random y),
      (G.induce ((G.induce A).cComponentOf (SWIGNode.random y))).bidirectedReachable
        (SWIGNode.random y) c := fun c hc =>
    G.induce_bidirectedReachable_cComponentOf hyAi (hreachA c hc)
  have hGreach : ∀ c ∈ (G.induce A).cComponentOf (SWIGNode.random y),
      G.bidirectedReachable (SWIGNode.random y) c := fun c hc =>
    (G.induce_observed_bidirectedReachable_iff hG _ _).mp
      (G.induce_bidirectedReachable_mono hG (subset_refl _) hA (hreachA c hc))
  have hTmem : G.cComponentOf (SWIGNode.random y) ∈ G.cComponentSet := by
    rw [SWIGGraph.cComponentSet]
    exact Finset.mem_image.mpr ⟨_, hyo, rfl⟩
  have hKT : (G.induce A).cComponentOf (SWIGNode.random y) ⊆
      G.cComponentOf (SWIGNode.random y) := fun c hc =>
    (G.mem_cComponentOf_iff_reachable hyo).mpr (hGreach c hc)
  have hTo : G.cComponentOf (SWIGNode.random y) ⊆ G.observed :=
    G.cComponentOf_subset_observed _
  have hex : (∃ C ∈ G.cComponentSet,
        (G.induce A).cComponentOf (SWIGNode.random y) ⊆ C ∧
          cFactorReachableRecB G fuel C
            ((G.induce A).cComponentOf (SWIGNode.random y)) = true) ↔
      cFactorReachableRecB G fuel (G.cComponentOf (SWIGNode.random y))
        ((G.induce A).cComponentOf (SWIGNode.random y)) = true := by
    constructor
    · rintro ⟨C, hC, hKC, h⟩
      rwa [G.cComponentOf_eq_of_mem_cComponentSet hC (hKC hyK)]
    · exact fun h => ⟨_, hTmem, hKT, h⟩
  rw [hex, cFactorReachableRecB_eq_identifyN G hG fuel hTo hKT hyK hconnK,
    ← G.ccIn_univ_pearlLift hG hKo hyK hGreach,
    identifyN_ccIn_univ_eq_identifyTop _ _ _ fuel hfuel]

/-- **Causalean's ID checker agrees with PearlDoCalculus's.** For [a standard single-world
intervention graph](hyp:G,hG), [an intervention set](hyp:X) [whose random copies are
observed](hyp:hX), [an outcome set of observed nodes](hyp:Y,hY) [containing no random copy
of an intervened variable](hyp:hXY), and [a fuel amount](hyp:fuel) [at least the number of
base variables plus one](hyp:hfuel), [Causalean's executable ID checker returns the same
answer as PearlDoCalculus's ID check on the translated graph, with the variables whose
random copy is not observed as latents and the random index set of the outcomes as
outcome](goal). -/
theorem idAlgorithm_eq_idCheck (G : SWIGGraph N) (hG : G.isStandard) (X : Finset N)
    (Y : Finset (SWIGNode N)) (hX : ∀ d ∈ X, SWIGNode.random d ∈ G.observed)
    (hY : Y ⊆ G.observed) (hXY : ∀ d ∈ X, SWIGNode.random d ∉ Y)
    (fuel : ℕ) (hfuel : Fintype.card N + 1 ≤ fuel) :
    idAlgorithm fuel G X Y =
      idCheck G.toPearlDAG G.pearlLatents X (SWIGNode.randomIndex Y) := by
  have hFix : ∀ D ∈ X, SWIGNode.fixed D ∉ G.fixed := by
    intro D _ h
    rw [show G.fixed = ∅ from hG] at h
    exact Finset.notMem_empty _ h
  have hV : interventionValid X G := ⟨hX, hFix⟩
  unfold idAlgorithm idCheck
  rw [dif_pos hV, decide_eq_true hY, decide_eq_true hXY, Bool.true_and, Bool.true_and,
    decide_eq_decide]
  constructor
  · intro h y hyS hyU hyX
    have hyo : SWIGNode.random y ∈ G.observed := by
      by_contra hn
      exact hyU (G.mem_pearlLatents.mpr hn)
    have hyA : SWIGNode.random y ∈
        (G.splitMono X hV.1 hV.2).dag.ancestralSet Y ∩ G.observed :=
      Finset.mem_inter.mpr
        ⟨(G.mem_ancestralSet_splitMono_random_iff hG X hV.1 hV.2 hY hXY y).mpr ⟨hyS, hyX⟩, hyo⟩
    have hS := h (((G.splitMono X hV.1 hV.2).induce
        ((G.splitMono X hV.1 hV.2).dag.ancestralSet Y)).cComponentOf (SWIGNode.random y))
      (by rw [SWIGGraph.cComponentSet]; exact Finset.mem_image.mpr ⟨_, hyA, rfl⟩)
    rw [G.splitMono_induce_cComponentOf_eq X hV.1 hV.2 _ hyA] at hS
    rw [G.ccIn_cutIn_eq_pearlLift hG X hV.1 hV.2 hY hXY hyA]
    exact (exists_cFactorReachableRecB_iff_identifyTop G hG fuel hfuel
      Finset.inter_subset_right hyA).mp hS
  · intro h S hS
    rw [SWIGGraph.cComponentSet, Finset.mem_image] at hS
    obtain ⟨v, hv, rfl⟩ := hS
    have hvA : v ∈ (G.splitMono X hV.1 hV.2).dag.ancestralSet Y ∩ G.observed := hv
    obtain ⟨y, rfl⟩ := G.observed_is_random v (Finset.mem_inter.mp hvA).2
    obtain ⟨hyS, hyX⟩ := (G.mem_ancestralSet_splitMono_random_iff hG X hV.1 hV.2 hY hXY
      y).mp (Finset.mem_inter.mp hvA).1
    have hq := h y hyS (G.notMem_pearlLatents_of_observed (Finset.mem_inter.mp hvA).2) hyX
    rw [G.ccIn_cutIn_eq_pearlLift hG X hV.1 hV.2 hY hXY hvA] at hq
    rw [G.splitMono_induce_cComponentOf_eq X hV.1 hV.2 _ hvA]
    exact (exists_cFactorReachableRecB_iff_identifyTop G hG fuel hfuel
      Finset.inter_subset_right hvA).mpr hq

/-- **`idAlgorithm` decides identifiability.** For [a standard single-world intervention
graph](hyp:G,hG), [an intervention set](hyp:X) [whose random copies are
observed](hyp:hX), [an outcome set of observed nodes](hyp:Y,hY) [containing no random copy
of an intervened variable](hyp:hXY), and [a fuel amount](hyp:fuel) [at least the number of
base variables plus one](hyp:hfuel), [Causalean's executable ID checker says yes exactly
when the effect of the intervention on the outcome indices is identifiable in the sense of
PearlDoCalculus's `Identification.Identifiable` on the translated graph: identifiable from
the law of the observed variables in every model on the translated graph, for every choice
of nonempty value types](goal). Identifiability here is PearlDoCalculus's notion, not
Causalean's own `IdentifiableUnder`; the same statement for `IdentifiableUnder`, when every
observed node has a latent parent, is `idAlgorithm_eq_true_iff_identifiableUnder`.

The observed set is the set of variables whose random copy is observed. The direction from
left to right is a second proof of soundness; the direction from right to left is the
completeness of `idAlgorithm`. -/
theorem idAlgorithm_eq_true_iff_identifiable (G : SWIGGraph N) (hG : G.isStandard)
    (X : Finset N) (Y : Finset (SWIGNode N)) (hX : ∀ d ∈ X, SWIGNode.random d ∈ G.observed)
    (hY : Y ⊆ G.observed) (hXY : ∀ d ∈ X, SWIGNode.random d ∉ Y)
    (fuel : ℕ) (hfuel : Fintype.card N + 1 ≤ fuel) :
    idAlgorithm fuel G X Y = true ↔
      ∀ (α : N → Type) [∀ v, Nonempty (α v)],
        Identification.Identifiable G.toPearlDAG α G.pearlLatentsᶜ X
          (SWIGNode.randomIndex Y) := by
  rw [idAlgorithm_eq_idCheck G hG X Y hX hY hXY fuel hfuel]
  refine Hedge.idCheck_iff _ _ _ _ G.pearlLatents_root ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_compl, G.mem_pearlLatents, not_not]
    exact hX d hd
  · intro n hn
    rw [Finset.mem_compl, G.mem_pearlLatents, not_not]
    exact hY (SWIGNode.mem_randomIndex.mp hn)
  · intro n hn hnX
    exact hXY n hnX (SWIGNode.mem_randomIndex.mp hn)

end Causalean.SCM.ID.Completeness
