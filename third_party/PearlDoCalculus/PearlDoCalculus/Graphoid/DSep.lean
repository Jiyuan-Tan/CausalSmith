/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Completeness.SetRules
public import PearlDoCalculus.Graphoid.Axioms

/-!
# d-separation is a compositional graphoid

d-separation of sets, `SetSound.DSeparatedSet G Z X Y` (every `x ∈ X` and `y ∈ Y` are
d-separated given `Z`), satisfies the axioms of conditional independence
(`Graphoid/Axioms`), and two more: intersection, with no positivity, and composition.

* *Decomposition* `X ⊥ Y ∪ W | Z → X ⊥ Y | Z` and *composition*
  `X ⊥ Y | Z → X ⊥ W | Z → X ⊥ Y ∪ W | Z` hold because the definition is pairwise
  (`dsep_decomp`, `dsep_composition`), with no hypotheses.
* *Symmetry*, *weak union* and *contraction* (`dsep_symm`, `dsep_weakUnion`,
  `dsep_contraction`) are transferred from probability. For pairwise disjoint sets,
  d-separation holds exactly when the independence holds in every model on `G`
  (`Completeness.dsepSet_iff`). By soundness (`SetSound.dsep_sound_set`) the hypotheses
  hold in every model; the axiom for joint laws, applied to `M.fullJoint`, gives the
  conclusion in every model; by completeness it is a d-separation. These three are stated
  for pairwise disjoint `X`, `Y`, `W`, `Z`.
* *Intersection* `X ⊥ Y | Z ∪ W → X ⊥ W | Z ∪ Y → X ⊥ Y ∪ W | Z` (`dsep_intersection`)
  cannot be transferred: in probability it needs positivity, and the models of the
  completeness proof are not positive. It has a direct proof, which needs only `X`
  disjoint from `Y ∪ W`. An open walk from `x ∈ X` to `Y ∪ W` given `Z` is cut at its
  first vertex `c` in `Y ∪ W` (`exists_first_open`). The cut walk has no interior vertex in
  `Y ∪ W`, so it stays open given `Z ∪ S` for every `S ⊆ Y ∪ W`: a non-collider outside `Z`
  and `Y ∪ W` is outside `Z ∪ S`, and a collider with a descendant in `Z` has one in
  `Z ∪ S`. If `c ∈ Y`, the walk is open given `Z ∪ W`; if `c ∈ W`, given `Z ∪ Y`.

**Main results.** `Graphoid.dsep_symm`, `Graphoid.dsep_decomp`, `Graphoid.dsep_weakUnion`,
`Graphoid.dsep_contraction`, `Graphoid.dsep_intersection`, `Graphoid.dsep_composition`,
`Graphoid.exists_first_open`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel SetSound

namespace Graphoid

variable {V : Type*} [DecidableEq V] [Fintype V] {G : DAG V} {X Y Z W : Finset V}

/-! ## Decomposition and composition -/

/-- **Decomposition** for d-separation. -/
theorem dsep_decomp (h : DSeparatedSet G Z X (Y ∪ W)) : DSeparatedSet G Z X Y :=
  fun x hx y hy => h x hx y (Finset.mem_union_left W hy)

/-- **Composition** for d-separation. -/
theorem dsep_composition (h1 : DSeparatedSet G Z X Y) (h2 : DSeparatedSet G Z X W) :
    DSeparatedSet G Z X (Y ∪ W) :=
  fun x hx y hy => (Finset.mem_union.mp hy).elim (h1 x hx y) (h2 x hx y)

/-! ## Symmetry, weak union and contraction, from probability -/

/-- Soundness, for joint laws: d-separation gives independence in the joint law of every
model. -/
lemma condIndep_of_dsep {α : V → Type*} (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (h : DSeparatedSet G Z X Y) (M : G.CausalModel α) : CondIndep M.fullJoint X Y Z :=
  (condIndep_fullJoint M X Y Z).mp (dsep_sound_set M X Y Z hXZ hYZ h)

/-- Completeness, for joint laws: independence in the joint law of every model with bit
vectors as values gives d-separation. -/
lemma dsep_of_condIndep (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hXY : Disjoint X Y)
    (h : ∀ (k : ℕ) (M : G.CausalModel (fun _ => Fin (k + 1) → Bool)),
      CondIndep M.fullJoint X Y Z) :
    DSeparatedSet G Z X Y :=
  (Completeness.dsepSet_iff G Z X Y hXZ hYZ hXY).mpr
    fun k M => (condIndep_fullJoint M X Y Z).mpr (h k M)

/-- **Symmetry** for d-separation of disjoint sets. -/
theorem dsep_symm (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hXY : Disjoint X Y)
    (h : DSeparatedSet G Z X Y) : DSeparatedSet G Z Y X :=
  dsep_of_condIndep hYZ hXZ hXY.symm
    fun _ M => condIndep_symm _ (condIndep_of_dsep hXZ hYZ h M)

/-- **Weak union** for d-separation of pairwise disjoint sets. -/
theorem dsep_weakUnion (hXY : Disjoint X Y) (hXW : Disjoint X W) (hXZ : Disjoint X Z)
    (hYW : Disjoint Y W) (hYZ : Disjoint Y Z) (hWZ : Disjoint W Z)
    (h : DSeparatedSet G Z X (Y ∪ W)) : DSeparatedSet G (Z ∪ W) X Y :=
  dsep_of_condIndep (Finset.disjoint_union_right.mpr ⟨hXZ, hXW⟩)
    (Finset.disjoint_union_right.mpr ⟨hYZ, hYW⟩) hXY
    fun _ M => condIndep_weakUnion _ hXY hYW.symm hYZ.symm
      (condIndep_of_dsep hXZ (Finset.disjoint_union_left.mpr ⟨hYZ, hWZ⟩) h M)

/-- **Contraction** for d-separation of pairwise disjoint sets. -/
theorem dsep_contraction (hXY : Disjoint X Y) (hXW : Disjoint X W) (hXZ : Disjoint X Z)
    (hYW : Disjoint Y W) (hYZ : Disjoint Y Z) (hWZ : Disjoint W Z)
    (h1 : DSeparatedSet G Z X Y) (h2 : DSeparatedSet G (Z ∪ Y) X W) :
    DSeparatedSet G Z X (Y ∪ W) :=
  dsep_of_condIndep hXZ (Finset.disjoint_union_left.mpr ⟨hYZ, hWZ⟩)
    (Finset.disjoint_union_right.mpr ⟨hXY, hXW⟩)
    fun _ M => condIndep_contraction _ (condIndep_of_dsep hXZ hYZ h1 M)
      (condIndep_of_dsep (Finset.disjoint_union_right.mpr ⟨hXZ, hXY⟩)
        (Finset.disjoint_union_right.mpr ⟨hWZ, hYW.symm⟩) h2 M)

/-! ## Intersection -/

/-- **Cutting an open walk at its first vertex in `T`.** A walk from `a ∉ T` to `b ∈ T`
that is open given `Z` has an initial part that ends at some `c ∈ T` and is open given
`Z ∪ S` for every `S ⊆ T`: its interior vertices are not in `T`. -/
lemma exists_first_open {Z T : Finset V} : ∀ {a b : V} (p : Walk G a b) (inc : Incoming),
    a ∉ T → b ∈ T → ¬ Walk.blockedAux Z inc p →
    ∃ c ∈ T, ∃ q : Walk G a c, ∀ S ⊆ T, ¬ Walk.blockedAux (Z ∪ S) inc q
  | _, _, .nil _, _, ha, hb, _ => absurd hb ha
  | a, _, .fwd (b := a₁) e rest, inc, ha, hb, hp => by
      have hrest : ¬ Walk.blockedAux Z .fwd rest := by
        cases inc <;> simp only [Walk.blockedAux, not_or] at hp <;> tauto
      have hstep : ∀ S ⊆ T, ∀ {c : V} (q : Walk G a₁ c),
          ¬ Walk.blockedAux (Z ∪ S) .fwd q → ¬ Walk.blockedAux (Z ∪ S) inc (.fwd e q) := by
        intro S hST c q hq
        have haS : a ∉ S := fun h => ha (hST h)
        cases inc <;> simp only [Walk.blockedAux, not_or, Finset.mem_union] at hp ⊢ <;> tauto
      by_cases h1 : a₁ ∈ T
      · exact ⟨a₁, h1, .fwd e (.nil a₁), fun S hST =>
          hstep S hST _ (by simp [Walk.blockedAux])⟩
      · obtain ⟨c, hc, q, hq⟩ := exists_first_open rest .fwd h1 hb hrest
        exact ⟨c, hc, .fwd e q, fun S hST => hstep S hST q (hq S hST)⟩
  | a, _, .bwd (b := a₁) e rest, inc, ha, hb, hp => by
      have hrest : ¬ Walk.blockedAux Z .bwd rest := by
        cases inc <;> simp only [Walk.blockedAux, not_or] at hp <;> tauto
      have hstep : ∀ S ⊆ T, ∀ {c : V} (q : Walk G a₁ c),
          ¬ Walk.blockedAux (Z ∪ S) .bwd q → ¬ Walk.blockedAux (Z ∪ S) inc (.bwd e q) := by
        intro S hST c q hq
        have haS : a ∉ S := fun h => ha (hST h)
        cases inc
        · simpa only [Walk.blockedAux] using hq
        · simp only [Walk.blockedAux, not_or] at hp ⊢
          exact ⟨fun hall => hp.1 fun z hz => hall z (Finset.mem_union_left S hz), hq⟩
        · simp only [Walk.blockedAux, not_or, Finset.mem_union] at hp ⊢
          exact ⟨⟨hp.1, haS⟩, hq⟩
      by_cases h1 : a₁ ∈ T
      · exact ⟨a₁, h1, .bwd e (.nil a₁), fun S hST =>
          hstep S hST _ (by simp [Walk.blockedAux])⟩
      · obtain ⟨c, hc, q, hq⟩ := exists_first_open rest .bwd h1 hb hrest
        exact ⟨c, hc, .bwd e q, fun S hST => hstep S hST q (hq S hST)⟩

/-- **Intersection** for d-separation, with no positivity: if `X` is disjoint from
`Y ∪ W`, then `X ⊥ Y | Z ∪ W` and `X ⊥ W | Z ∪ Y` give `X ⊥ Y ∪ W | Z`. -/
theorem dsep_intersection (hX : Disjoint X (Y ∪ W))
    (h1 : DSeparatedSet G (Z ∪ W) X Y) (h2 : DSeparatedSet G (Z ∪ Y) X W) :
    DSeparatedSet G Z X (Y ∪ W) := by
  intro x hx t ht
  refine dsepPath_of_dsep fun p => ?_
  by_contra hp
  obtain ⟨c, hc, q, hq⟩ :=
    exists_first_open p .start (Finset.disjoint_left.mp hX hx) ht hp
  rcases Finset.mem_union.mp hc with hcY | hcW
  · exact hq W Finset.subset_union_right (dsep_of_dsepPath (h1 x hx c hcY) q)
  · exact hq Y Finset.subset_union_left (dsep_of_dsepPath (h2 x hx c hcW) q)

end Graphoid
