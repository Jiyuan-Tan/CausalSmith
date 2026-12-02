/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Computable.Reach
public import PearlDoCalculus.Soundness.SetSound

/-!
# d-separation is decidable: the converse of Bayes-ball

`Soundness/BayesBall` proves one direction of the correctness of the Bayes-ball search:
every run of the ball traces an open walk, so d-separated vertices cannot reach each other
(`BayesBall.not_bbReachable_of_dSeparated`). This file proves the converse and uses the
two directions to decide d-separation by a computed search (`docs/design-computable.md`,
step 1).

**The converse.** Every open walk is a run of the ball: read along the walk, a
non-collider outside `Z` lets the ball pass, and an open collider (an ancestor of `Z`)
bounces it back (`bbReachable_of_not_blockedAux`, by induction on the walk). The start of
a walk is not interior, so it may lie in `Z`; the ball, which treats its start as a vertex
it passes through, needs `x ∉ Z`. With that assumption the ball decides d-separation
(`dSeparated_of_not_bbReachable`, `dSeparated_iff_not_bbReachable`).

**The decision procedure.** To decide d-separation without any assumption on `x`, the
search starts one step after `x`: in a child of `x`, coming from a parent, and in a parent
of `x`, coming from a child (`startSet`). Then `x` and `y` are d-separated by `Z` exactly
when `x ≠ y` and no state at `y` is reached from these start states
(`dSeparated_iff_ball`). The ancestors of `Z` are computed by `Computable.ancSet` and the
reachable states by `Computable.reachSet`, so `dsepB` is a `Bool` that computes, and it
agrees with `DAG.DSeparated` (`dsepB_iff`). Through the equivalence of walks and paths
(`DAG.dsepPath_iff_dsep`) the same holds for `DAG.DSeparatedPath` and for the sets of
`SetSound.DSeparatedSet` (`dsepSetB_iff`). The three are `Decidable` instances, so
`decide` proves d-separation statements on concrete graphs.

**Main results.** `Computable.bbReachable_iff`, `Computable.bbReachable_of_not_blockedAux`,
`Computable.dSeparated_of_not_bbReachable`, `Computable.dSeparated_iff_not_bbReachable`,
`Computable.dSeparated_iff_ball`, `Computable.dsepB`, `Computable.dsepB_iff`,
`Computable.dsepSetB`, `Computable.dsepSetB_iff`, the instances
`Computable.decDSeparated`, `Computable.decDSeparatedPath`, `Computable.decDSeparatedSet`.
-/

@[expose] public section

open PearlDoCalculus DAG BayesBall

namespace Computable

variable {V : Type*} [DecidableEq V] [Fintype V]

/-! ## The states of the ball as a finite type -/

/-- A ball state is a vertex and a direction. -/
def ballEquiv : BallState V ≃ V × BallDir where
  toFun s := (s.node, s.dir)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (BallState V) := Fintype.ofEquiv _ ballEquiv.symm

/-- One move of the ball is decidable. -/
instance decBbNext (G : DAG V) (Z anc : Finset V) : DecidableRel (bbNext G Z anc) :=
  fun s t =>
    match s with
    | ⟨n, .fromChild⟩ => inferInstanceAs (Decidable (n ∉ Z ∧
        ((G.edge t.node n ∧ t.dir = .fromChild) ∨ (G.edge n t.node ∧ t.dir = .fromParent))))
    | ⟨n, .fromParent⟩ => inferInstanceAs (Decidable (
        (n ∉ Z ∧ G.edge n t.node ∧ t.dir = .fromParent) ∨
        (n ∈ anc ∧ G.edge t.node n ∧ t.dir = .fromChild)))

/-- The runs of the ball, with the ancestors of `Z` computed by `ancSet`. -/
theorem bbReachable_iff (G : DAG V) (Z : Finset V) (s t : BallState V) :
    bbReachable G Z s t ↔ Relation.ReflTransGen (bbNext G Z (ancSet G Z)) s t := by
  classical
  unfold bbReachable
  dsimp only
  congr! 2
  ext v
  rw [mem_ancSet, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ v, h⟩⟩

/-! ## The converse of Bayes-ball -/

/-- **Every open walk is a run of the ball.** A walk from `m` to `t` with no blocking
vertex, read with the incoming direction of `d1`, is traced by the ball from `(m, d1)` to
some state at `t`. -/
theorem bbReachable_of_not_blockedAux (G : DAG V) (Z : Finset V) {m t : V}
    (p : Walk G m t) (d1 : BallDir) (h : ¬ Walk.blockedAux (G := G) Z (incomingOfDir d1) p) :
    ∃ d2, bbReachable G Z ⟨m, d1⟩ ⟨t, d2⟩ := by
  simp only [bbReachable_iff]
  induction p generalizing d1 with
  | nil v => exact ⟨d1, Relation.ReflTransGen.refl⟩
  | @fwd a b c e rest ih =>
    cases d1 <;> simp only [incomingOfDir, Walk.blockedAux, not_or] at h
    · obtain ⟨d2, hr⟩ := ih .fromParent h.2
      exact ⟨d2, Relation.ReflTransGen.head (b := ⟨b, .fromParent⟩) ⟨h.1, Or.inr ⟨e, rfl⟩⟩ hr⟩
    · obtain ⟨d2, hr⟩ := ih .fromParent h.2
      exact ⟨d2, Relation.ReflTransGen.head (b := ⟨b, .fromParent⟩) (Or.inl ⟨h.1, e, rfl⟩) hr⟩
  | @bwd a b c e rest ih =>
    cases d1 <;> simp only [incomingOfDir, Walk.blockedAux, not_or] at h
    · obtain ⟨d2, hr⟩ := ih .fromChild h.2
      exact ⟨d2, Relation.ReflTransGen.head (b := ⟨b, .fromChild⟩) ⟨h.1, Or.inl ⟨e, rfl⟩⟩ hr⟩
    · obtain ⟨d2, hr⟩ := ih .fromChild h.2
      have hanc : a ∈ ancSet G Z := by
        rw [mem_ancSet]
        simpa only [not_forall, not_not, exists_prop] using h.1
      exact ⟨d2, Relation.ReflTransGen.head (b := ⟨b, .fromChild⟩) (Or.inr ⟨hanc, e, rfl⟩) hr⟩

/-- For a start outside `Z`, the start of a walk may be read as interior: it does not
block. -/
lemma blockedAux_bwd_of_notMem (G : DAG V) (Z : Finset V) {x y : V} (hx : x ∉ Z)
    (p : Walk G x y) (h : Walk.Open Z p) : ¬ Walk.blockedAux (G := G) Z .bwd p := by
  unfold Walk.Open Walk.Blocked at h
  cases p <;> simp_all [Walk.blockedAux]

/-- **The converse of Bayes-ball**: for `x ∉ Z`, if the ball started at `x` cannot reach
`y`, then `x` and `y` are d-separated by `Z`. -/
theorem dSeparated_of_not_bbReachable (G : DAG V) (Z : Finset V) {x y : V} (hx : x ∉ Z)
    (h : ∀ d2, ¬ bbReachable G Z ⟨x, .fromChild⟩ ⟨y, d2⟩) : G.DSeparated Z x y := by
  intro p
  by_contra hp
  obtain ⟨d2, hr⟩ := bbReachable_of_not_blockedAux G Z p .fromChild
    (blockedAux_bwd_of_notMem G Z hx p hp)
  exact h d2 hr

/-- **Bayes-ball decides d-separation** for `x ∉ Z`. -/
theorem dSeparated_iff_not_bbReachable (G : DAG V) (Z : Finset V) {x y : V} (hx : x ∉ Z) :
    G.DSeparated Z x y ↔ ∀ d1 d2, ¬ bbReachable G Z ⟨x, d1⟩ ⟨y, d2⟩ :=
  ⟨not_bbReachable_of_dSeparated G Z x y,
    fun h => dSeparated_of_not_bbReachable G Z hx (h .fromChild)⟩

/-! ## The decision procedure -/

/-- **The start states** of the search from `x`: a child of `x`, entered from its parent,
and a parent of `x`, entered from its child. -/
def startSet (G : DAG V) (x : V) : Finset (BallState V) :=
  Finset.univ.filter fun s =>
    (G.edge x s.node ∧ s.dir = .fromParent) ∨ (G.edge s.node x ∧ s.dir = .fromChild)

/-- **d-separation by the ball, for any `x`**: `x ≠ y`, and no state at `y` is reached
from the start states of `x`. -/
theorem dSeparated_iff_ball (G : DAG V) (Z : Finset V) (x y : V) :
    G.DSeparated Z x y ↔ x ≠ y ∧
      ∀ s ∈ startSet G x, ∀ d, ¬ Relation.ReflTransGen (bbNext G Z (ancSet G Z)) s ⟨y, d⟩ := by
  constructor
  · intro hsep
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact Walk.not_blocked_nil Z x (hsep (Walk.nil x))
    · intro s hs d hr
      rw [← bbReachable_iff] at hr
      obtain ⟨n, d1⟩ := s
      obtain ⟨q, hq⟩ := not_blocked_of_bbReachable G Z n y d1 d hr
      simp only [startSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rcases hs with ⟨e, rfl⟩ | ⟨e, rfl⟩
      · exact hq (hsep (Walk.fwd e q))
      · exact hq (hsep (Walk.bwd e q))
  · rintro ⟨hxy, h⟩ p
    by_contra hp
    unfold Walk.Blocked at hp
    cases p with
    | nil => exact hxy rfl
    | @fwd _ b _ e rest =>
      obtain ⟨d, hr⟩ := bbReachable_of_not_blockedAux G Z rest .fromParent hp
      rw [bbReachable_iff] at hr
      exact h ⟨b, .fromParent⟩ (by simp [startSet, e]) d hr
    | @bwd _ b _ e rest =>
      obtain ⟨d, hr⟩ := bbReachable_of_not_blockedAux G Z rest .fromChild hp
      rw [bbReachable_iff] at hr
      exact h ⟨b, .fromChild⟩ (by simp [startSet, e]) d hr

/-- **d-separation, computed**: `x ≠ y`, and the states that the ball reaches from the
start states of `x` contain no state at `y`. -/
def dsepB (G : DAG V) (Z : Finset V) (x y : V) : Bool :=
  decide (x ≠ y ∧ ∀ d : BallDir,
    (⟨y, d⟩ : BallState V) ∉ reachSet (bbNext G Z (ancSet G Z)) (startSet G x))

/-- **The computed check agrees with d-separation.** -/
theorem dsepB_iff (G : DAG V) (Z : Finset V) (x y : V) :
    dsepB G Z x y = true ↔ G.DSeparated Z x y := by
  rw [dsepB, decide_eq_true_iff, dSeparated_iff_ball]
  simp only [mem_reachSet, not_exists, not_and]
  exact and_congr_right fun _ => ⟨fun h s hs d => h d s hs, fun h d s hs => h s hs d⟩

/-- d-separation of two vertices is decidable, by `dsepB`. -/
instance decDSeparated (G : DAG V) (Z : Finset V) (x y : V) : Decidable (G.DSeparated Z x y) :=
  decidable_of_iff _ (dsepB_iff G Z x y)

/-- Path-based d-separation is decidable, by `dsepB`. -/
instance decDSeparatedPath (G : DAG V) (Z : Finset V) (x y : V) :
    Decidable (G.DSeparatedPath Z x y) :=
  decidable_of_iff _ ((dsepB_iff G Z x y).trans dsepPath_iff_dsep.symm)

/-- **d-separation of sets, computed**: every pair is d-separated. -/
def dsepSetB (G : DAG V) (Z X Y : Finset V) : Bool :=
  decide (∀ x ∈ X, ∀ y ∈ Y, dsepB G Z x y = true)

/-- **The computed check agrees with `SetSound.DSeparatedSet`.** -/
theorem dsepSetB_iff (G : DAG V) (Z X Y : Finset V) :
    dsepSetB G Z X Y = true ↔ SetSound.DSeparatedSet G Z X Y := by
  rw [dsepSetB, decide_eq_true_iff, SetSound.DSeparatedSet]
  simp only [dsepB_iff, dsepPath_iff_dsep]

/-- d-separation of sets is decidable, by `dsepSetB`. -/
instance decDSeparatedSet (G : DAG V) (Z X Y : Finset V) :
    Decidable (SetSound.DSeparatedSet G Z X Y) :=
  decidable_of_iff _ (dsepSetB_iff G Z X Y)

end Computable
