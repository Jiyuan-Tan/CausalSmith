/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Idc.Brook
public import PearlDoCalculus.Idc.ReadUniform
public import PearlDoCalculus.DoCalc.Positivity

/-!
# The switch site: where the hedge models differ on an unread coordinate

Case 2 of the completeness of IDC (`docs/design-idc.md`, "Part B, step 3", step 3) starts
from a hedge `F ⊊ F'` for `P_x(W)` and its product models `MP … false` and `MP … true`
(`Hedge/Product`), with `W` in the role of `Y`. They have the same positive observed law
and different `P_x(W)`. This file finds a node `W0 ∈ W`, a value `t` of `W` and a new
value `y` of `W0` that differs from `t W0` only in coordinates no kernel reads, such that
the two models give different cross ratios: `P₁(t) · P₂(t') ≠ P₂(t) · P₁(t')` with `t'`
the value `t` with `W0` set to `y`. The switch of the next files is placed there.

**What is read.** A kernel of the product models reads the value of an observed node only
through its first coordinate `a`, and only for the observed non-roots of `F'` (the `nxt`
children, `NX`); the tail bit `b` of a node of `W` is read by no kernel, since tails stop
at `W`. The *read nodes* `RW` are the nodes of `W` that are observed non-roots of `F'`,
and the read part of a value is `a` at a read node and nothing elsewhere (`rdW`).

**How the proof goes.** Suppose the cross ratios agree for every change of one node that
keeps its read part. The laws of `W` under `do(x)` are positive (`DoCalc` positivity, from
`PM.pos2` and `PM.marg2_eq`), and the fibers of the read parts have the same mass in both
models: that mass is the law of the read values, the same in both by Lemma U
(`PM.read_law_eq`; `fiberMass_marginal`). Brook's lemma (`Idc.eq_of_cross`) then makes
the two laws of `W` equal, so the parity `Yb` of the tail bits on `W` has the same law.
But it is fair in `MP false` (`PM.Yb_half`) and biased in `MP true` (`PM.Yb_biased`).

**Main results.** `PM.RW`, `PM.rdW`, `PM.fiberMass_marginal`, `PM.switch_site`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Identification Identification.CFactor
open IdAlgo

namespace Hedge
namespace PM

variable {V : Type*} [DecidableEq V] [Fintype V]

section site

variable (G : DAG V) (U F F' : Finset V) (D : Data V) (X W : Finset V)

/-- The read nodes of `W`: the nodes of `W` that are observed non-roots of `F'`. -/
def RW : Finset V := W.filter (fun w => w ∈ F' ∧ w ∉ U ∧ w ∉ rootsIn G F)

/-- The read nodes of `W` lie in `W`. -/
lemma RW_sub {w : V} (hw : w ∈ RW G U F F' W) : w ∈ W := (Finset.mem_filter.mp hw).1

/-- The read part of a value at a node of `W`: its first coordinate at a read node,
nothing elsewhere. -/
def rdW (v : {v // v ∈ W}) (z : Val2 U v.1) : ZMod 2 :=
  if v.1 ∈ RW G U F F' W then rd z.1 0 else 0

/-- The read values of an assignment to `W`. -/
def readW (t : Assignment (α := Val2 U) W) : {w // w ∈ RW G U F F' W} → ZMod 2 :=
  fun w => rd (t ⟨w.1, RW_sub G U F F' W w.2⟩).1 0

/-- Two assignments to `W` have the same read parts exactly when they have the same read
values. -/
lemma rdW_iff (t t' : Assignment (α := Val2 U) W) :
    (∀ v, rdW G U F F' W v (t' v) = rdW G U F F' W v (t v)) ↔
      readW G U F F' W t' = readW G U F F' W t := by
  constructor
  · intro h
    funext w
    have e := h ⟨w.1, RW_sub G U F F' W w.2⟩
    unfold rdW at e
    rwa [if_pos w.2, if_pos w.2] at e
  · intro h v
    unfold rdW
    split_ifs with hv
    · exact congrFun h ⟨v.1, hv⟩
    · rfl

/-- **The fiber mass is the law of the read values.** For the marginal on `W` of a law
on full assignments, the mass of the fiber of `t` is the probability that the read values
are those of `t`. -/
lemma fiberMass_marginal (J : PMF (Assignment (α := Val2 U) (Finset.univ : Finset V)))
    (t : Assignment (α := Val2 U) W) :
    Idc.fiberMass (fun t' => J.map (Assignment.restrict (Finset.subset_univ W)) t')
        (rdW G U F F' W) t =
      J.map (readS U (RW G U F F' W)) (readW G U F F' W t) := by
  have h1 : Idc.fiberMass (fun t' => J.map (Assignment.restrict (Finset.subset_univ W)) t')
      (rdW G U F F' W) t = (J.map (Assignment.restrict (Finset.subset_univ W))).toOuterMeasure
        {t' | readW G U F F' W t' = readW G U F F' W t} := by
    unfold Idc.fiberMass
    rw [PMF.toOuterMeasure_apply]
    refine (tsum_fintype (L := SummationFilter.unconditional _) _).symm.trans
      (tsum_congr fun t' => ?_)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, rdW_iff]
  rw [h1, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply]
  rfl

/-- **The switch site.** For a hedge for `P_x(W)`, with `X` and `W` observed and
disjoint, and for every intervention value `x`, there are a node `W0 ∈ W`, a value `t` of
`W` and a value `y` of `W0` with the same read part as `t W0`, at which the two product
models give different cross ratios under `do(x)`. -/
theorem switch_site (hH : IsHedge G U X W F F') (hD : Good G U F F' D)
    (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hXU : ∀ v ∈ X, v ∉ U) (hWU : ∀ w ∈ W, w ∉ U)
    (hWX : ∀ w ∈ W, w ∉ X) {d d' : V → ℕ}
    (T : ParTree (OF U F) D.ρ D.par d) (T' : ParTree (OF U F') D.ρ D.par d')
    (x : Assignment (α := Val2 U) X) :
    ∃ (w0 : {v // v ∈ W}) (t : Assignment (α := Val2 U) W) (y : Val2 U w0.1),
      rdW G U F F' W w0 y = rdW G U F F' W w0 (t w0) ∧
      (doModel (MP G U F F' D X W false) X x).marginal W t *
          (doModel (MP G U F F' D X W true) X x).marginal W (Function.update t w0 y) ≠
        (doModel (MP G U F F' D X W true) X x).marginal W t *
          (doModel (MP G U F F' D X W false) X x).marginal W (Function.update t w0 y) := by
  by_contra hcon
  have hXO : X ⊆ Uᶜ := fun v hv => Finset.mem_compl.mpr (hXU v hv)
  have hWO : W ⊆ Uᶜ := fun v hv => Finset.mem_compl.mpr (hWU v hv)
  have hpos1 : ∀ a, (MP G U F F' D X W false).marginal Uᶜ a ≠ 0 :=
    pos2 G U F F' D X W hH hD T' (fun v hv => Finset.mem_compl.mp hv)
  have hpos2 : ∀ a, (MP G U F F' D X W true).marginal Uᶜ a ≠ 0 := fun a => by
    rw [← marg2_eq G U F F' D X W hH hD hroot T (fun v hv => Finset.mem_compl.mp hv)]
    exact hpos1 a
  have hnz : ∀ two : Bool, (∀ a, (MP G U F F' D X W two).marginal Uᶜ a ≠ 0) →
      ∀ t, (doModel (MP G U F F' D X W two) X x).marginal W t ≠ 0 := fun two hp t =>
    DoCalc.doModel_marginal_ne_zero _ U X hXO hp x W hWO t
      (fun v hvS hvX => absurd hvX (hWX v hvS))
  -- Brook's lemma: the two laws of `W` under `do(x)` are equal
  have heq := Idc.eq_of_cross (β := fun v : {v // v ∈ W} => Val2 U v.1)
    (fun t => (doModel (MP G U F F' D X W false) X x).marginal W t)
    (fun t => (doModel (MP G U F F' D X W true) X x).marginal W t)
    (hnz false hpos1) (hnz true hpos2) (fun _ => PMF.apply_ne_top _ _)
    (fun _ => PMF.apply_ne_top _ _) (rdW G U F F' W)
    (fun i t y hy => by
      by_contra hne
      exact hcon ⟨i, t, y, hy, hne⟩)
    (fun t => by
      unfold CausalModel.marginal
      rw [fiberMass_marginal, fiberMass_marginal,
        read_law_eq G U F F' D X W hH hD hroot hXU T T' (RW G U F F' W)
          (fun w hw => ⟨(Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).2.2.1,
            (Finset.mem_filter.mp hw).2.2.2, hWX w (RW_sub G U F F' W hw)⟩) x])
    (fun t => by
      unfold CausalModel.marginal
      rw [fiberMass_marginal]
      exact PMF.apply_ne_top _ _)
  have hmarg : (doModel (MP G U F F' D X W false) X x).marginal W =
      (doModel (MP G U F F' D X W true) X x).marginal W := PMF.ext (congrFun heq)
  -- so the parity `Yb` on `W` has the same law in both models
  have hq : (doModel (MP G U F F' D X W false) X x).fullJoint.map (Yb U W) =
      (doModel (MP G U F F' D X W true) X x).fullJoint.map (Yb U W) := by
    rw [← Yb_comp U W, ← PMF.map_comp, ← PMF.map_comp]
    exact congrArg (fun q => q.map (YbY U W)) hmarg
  have h1 := Yb_half G U F F' D X W hH hD hroot hXU T' x
  have h2 := Yb_biased G U F F' D X W hH hD hroot hWU hWX x
  rw [hq] at h1
  exact h2 h1.symm

end site

end PM
end Hedge
