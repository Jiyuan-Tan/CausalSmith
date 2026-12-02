/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Idc.BitNet
public import PearlDoCalculus.Idc.BackdoorPath

/-!
# The path channel

Case 2 of the completeness of IDC (`docs/design-idc.md`, "Part B, step 3", step 5) adds to
the hedge models a *path channel* along the back-door path `v 0 = y₀, …, v k = W0` of
`Idc/BackdoorPath`, with the chains of its colliders. Every role on the path and the
chains gets its own bit, a coordinate of the node's value:

* position `t < k` of the path has the coordinate `πc t`; its bit is the sum of the bits
  of its neighbours on the path that point into it, plus noise (`noise`, `1` with
  probability `1/4`), or a fair coin if `v t` is latent;
* step `i ≥ 1` of the chain of a collider `v t ∉ W` has the coordinate `cc t i`; its bit is
  the bit of step `i − 1` plus noise;
* every other coordinate is a fair coin.

This file defines the channel and writes its bits as sums of noise terms; Lemma P, that
the channel carries the bit `δ` read by `W0` to `y₀`, is proved in `Idc/LemmaP`.

**How.**

1. *The channel* (`chanSpec`). A bit network in the sense of `Idc/BitNet`, so its law under
   `do(x)` is a product of independent noise laws at the noise terms.
2. *Treks* (`srcL`, `fT`, `left`). Between two colliders the path is a trek: a run of edges
   pointing left, a source, and a run pointing right. `srcL e` is the source of the trek of
   a position with a right edge, `left e` the left end of the run before it, `fT a` the
   first right edge from `a`. A positive `left e` is a collider (`left_isC`).
3. *The bits as sums of noise terms* (`bit_end`, `bit_left`, `bit_coll`, `bit_chain`). The
   bit of a position with a right edge is the sum of the noise terms from the source of
   its trek; the bit of the left end of a trek is the sum up to its source; a collider
   adds its own noise to the bits of its two neighbours, and a chain one noise per step.
4. *Forms* (`πs`, `chS`, `oη`, `obs`). The same sums written for any vector of noise terms,
   with the observation `oη t` of a collider (the collider itself if it lies in `W`, else
   the end of its chain), and the coordinates each form reads (`RdOn`, `below`).

**Main results.** `Idc.chanSpec`, `Idc.BPath.srcL`, `Idc.BPath.left_isC`, `Idc.bit_end`,
`Idc.bit_left`, `Idc.bit_coll`, `Idc.bit_chain`, `Idc.BPath.oη`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus
open scoped ENNReal

namespace Idc

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The coordinates of the path channel at a node: a position index and a level. -/
abbrev PK (V : Type*) [Fintype V] := Fin (Fintype.card V) × Fin (Fintype.card V)

section channel

variable {G : DAG V} {X Y W : Finset V} {w0 : V} (P : BPath G X Y W w0)

/-- The type of nodes is not empty. -/
lemma BPath.card_pos (P : BPath G X Y W w0) : 0 < Fintype.card V :=
  lt_of_le_of_lt (Nat.zero_le _) P.hkn

/-- A number as an index below `|V|`. -/
def BPath.fi (P : BPath G X Y W w0) (t : ℕ) : Fin (Fintype.card V) :=
  ⟨t % Fintype.card V, Nat.mod_lt _ P.card_pos⟩

lemma BPath.fi_val (P : BPath G X Y W w0) {t : ℕ} (ht : t < Fintype.card V) :
    (P.fi t).val = t := Nat.mod_eq_of_lt ht

/-- The coordinate of position `t` of the path. -/
def BPath.πc (t : ℕ) : V × PK V := (P.v t, (P.fi t, P.fi 0))

/-- The coordinate of step `i` of the chain of the collider at position `t`. -/
def BPath.cc (t i : ℕ) : V × PK V := (P.ch t i, (P.fi t, P.fi i))

/-- Position `t` is a collider. -/
def BPath.isC (t : ℕ) : Prop := 0 < t ∧ t < P.k ∧ P.d (t - 1) = true ∧ P.d t = false

/-- Position `t` is a collider outside `W`, so it has a chain. -/
def BPath.hasCh (t : ℕ) : Prop := P.isC t ∧ P.v t ∉ W

/-- The coordinate `e` is the role of a position of the path. -/
def BPath.πRole (e : V × PK V) : Prop :=
  e.2.2.val = 0 ∧ e.2.1.val < P.k ∧ e.1 = P.v e.2.1.val

/-- The coordinate `e` is the role of a step of a chain. -/
def BPath.chRole (e : V × PK V) : Prop :=
  0 < e.2.2.val ∧ P.hasCh e.2.1.val ∧ e.2.2.val ≤ P.m e.2.1.val ∧ e.1 = P.ch e.2.1.val e.2.2.val

open Classical in
/-- The inputs of a coordinate of the path channel. -/
noncomputable def BPath.inp (e : V × PK V) : Finset (V × PK V) :=
  if P.πRole e then
    (if 0 < e.2.1.val ∧ P.d (e.2.1.val - 1) = true then {P.πc (e.2.1.val - 1)} else ∅) ∪
      (if P.d e.2.1.val = false then {P.πc (e.2.1.val + 1)} else ∅)
  else if P.chRole e then {P.cc e.2.1.val (e.2.2.val - 1)}
  else ∅

/-- The fair coin. -/
noncomputable def fair : PMF (ZMod 2) := PMF.uniformOfFintype (ZMod 2)

open Classical in
/-- The noise law of a coordinate of the path channel. -/
noncomputable def BPath.law (U : Finset V) (e : V × PK V) : PMF (ZMod 2) :=
  if P.πRole e then (if e.1 ∈ U then fair else Hedge.PM.noise)
  else if P.chRole e then Hedge.PM.noise
  else fair

/-- The inputs of a coordinate are bits of parents. -/
lemma BPath.inp_edge (e e' : V × PK V) (h : e' ∈ P.inp e) : G.edge e'.1 e.1 := by
  classical
  unfold BPath.inp at h
  by_cases hπ : P.πRole e
  · rw [if_pos hπ] at h
    obtain ⟨-, ht, he⟩ := hπ
    rcases Finset.mem_union.mp h with h1 | h1
    · by_cases hc : 0 < e.2.1.val ∧ P.d (e.2.1.val - 1) = true
      · rw [if_pos hc, Finset.mem_singleton] at h1
        rw [h1, he]
        have := P.fwd (e.2.1.val - 1) (by omega) hc.2
        rwa [show e.2.1.val - 1 + 1 = e.2.1.val by omega] at this
      · rw [if_neg hc] at h1
        exact absurd h1 (Finset.notMem_empty _)
    · by_cases hc : P.d e.2.1.val = false
      · rw [if_pos hc, Finset.mem_singleton] at h1
        rw [h1, he]
        exact P.bwd e.2.1.val ht hc
      · rw [if_neg hc] at h1
        exact absurd h1 (Finset.notMem_empty _)
  · rw [if_neg hπ] at h
    by_cases hch : P.chRole e
    · rw [if_pos hch, Finset.mem_singleton] at h
      obtain ⟨h0, ⟨⟨ht0, htk, hd1, hd2⟩, hw⟩, hm, he⟩ := hch
      rw [h, he]
      have := (P.chain e.2.1.val htk ht0 hd1 hd2 hw).2.2.2.1 (e.2.2.val - 1) (by omega)
      rwa [show e.2.2.val - 1 + 1 = e.2.2.val by omega] at this
    · rw [if_neg hch] at h
      exact absurd h (Finset.notMem_empty _)

/-- **The path channel** as a bit network on `G`. -/
noncomputable def chanSpec (U : Finset V) : BitSpec G (PK V) where
  inp v c := P.inp (v, c)
  law v c := P.law U (v, c)
  edge v c e he := P.inp_edge (v, c) e he

/-! ### The roles of the positions and the chains -/

/-- Position `t < k` has its role. -/
lemma BPath.πRole_πc {t : ℕ} (ht : t < P.k) : P.πRole (P.πc t) := by
  refine ⟨?_, ?_, ?_⟩
  · show (P.fi 0).val = 0
    exact P.fi_val P.card_pos
  · show (P.fi t).val < P.k
    rw [P.fi_val (ht.trans P.hkn)]
    exact ht
  · show P.v t = P.v (P.fi t).val
    rw [P.fi_val (ht.trans P.hkn)]

/-- The position index of `πc t`. -/
lemma BPath.πc_pos {t : ℕ} (ht : t < Fintype.card V) : (P.πc t).2.1.val = t := P.fi_val ht

/-- The inputs of the role of position `t`. -/
lemma BPath.inp_πc {t : ℕ} (ht : t < P.k) :
    P.inp (P.πc t) = (if 0 < t ∧ P.d (t - 1) = true then {P.πc (t - 1)} else ∅) ∪
      (if P.d t = false then {P.πc (t + 1)} else ∅) := by
  classical
  unfold BPath.inp
  rw [if_pos (P.πRole_πc ht), P.πc_pos (ht.trans P.hkn)]

/-- The law of the role of position `t`. -/
lemma BPath.law_πc (U : Finset V) {t : ℕ} (ht : t < P.k) :
    P.law U (P.πc t) = if P.v t ∈ U then fair else Hedge.PM.noise := by
  classical
  unfold BPath.law
  rw [if_pos (P.πRole_πc ht)]
  rfl

/-- The roles of the chains are not roles of the path. -/
lemma BPath.not_πRole_cc {t i : ℕ} (hi : 0 < i) (him : i < Fintype.card V) :
    ¬ P.πRole (P.cc t i) := fun h => by
  have := h.1
  simp only [BPath.cc] at this
  rw [P.fi_val him] at this
  omega

/-- Step `i` of the chain of a collider outside `W` has its role. -/
lemma BPath.chRole_cc {t i : ℕ} (ht : P.hasCh t) (hi : 0 < i) (him : i ≤ P.m t) :
    P.chRole (P.cc t i) := by
  have htk : t < Fintype.card V := ht.1.2.1.trans P.hkn
  have hm := (P.chain t ht.1.2.1 ht.1.1 ht.1.2.2.1 ht.1.2.2.2 ht.2).2.1
  have hin : i < Fintype.card V := lt_of_le_of_lt him hm
  unfold BPath.chRole BPath.cc
  simp only [P.fi_val htk, P.fi_val hin]
  exact ⟨hi, ht, him, trivial⟩

/-- The inputs of step `i ≥ 1` of a chain. -/
lemma BPath.inp_cc {t i : ℕ} (ht : P.hasCh t) (hi : 0 < i) (him : i ≤ P.m t) :
    P.inp (P.cc t i) = {P.cc t (i - 1)} := by
  classical
  have htk : t < Fintype.card V := ht.1.2.1.trans P.hkn
  have hm := (P.chain t ht.1.2.1 ht.1.1 ht.1.2.2.1 ht.1.2.2.2 ht.2).2.1
  have hin : i < Fintype.card V := lt_of_le_of_lt him hm
  unfold BPath.inp
  rw [if_neg (P.not_πRole_cc hi hin), if_pos (P.chRole_cc ht hi him)]
  simp only [BPath.cc]
  rw [P.fi_val htk, P.fi_val hin]

/-- The law of step `i ≥ 1` of a chain is `noise`. -/
lemma BPath.law_cc (U : Finset V) {t i : ℕ} (ht : P.hasCh t) (hi : 0 < i) (him : i ≤ P.m t) :
    P.law U (P.cc t i) = Hedge.PM.noise := by
  classical
  have hm := (P.chain t ht.1.2.1 ht.1.1 ht.1.2.2.1 ht.1.2.2.2 ht.2).2.1
  unfold BPath.law
  rw [if_neg (P.not_πRole_cc hi (lt_of_le_of_lt him hm)), if_pos (P.chRole_cc ht hi him)]

/-- Step `0` of a chain is the role of the collider. -/
lemma BPath.cc_zero {t : ℕ} (ht : P.hasCh t) : P.cc t 0 = P.πc t := by
  simp only [BPath.cc, BPath.πc]
  rw [(P.chain t ht.1.2.1 ht.1.1 ht.1.2.2.1 ht.1.2.2.2 ht.2).2.2.1]

end channel

/-! ## Treks: sources, left ends and the first right edge -/

section treks

variable {G : DAG V} {X Y W : Finset V} {w0 : V} (P : BPath G X Y W w0)

open Classical in
/-- The source of the trek of `e`: the smallest `s ≤ e` with every edge between `s` and
`e` pointing right. -/
noncomputable def BPath.srcL (e : ℕ) : ℕ :=
  Nat.find (⟨e, le_rfl, fun _ h1 h2 => absurd h2 (not_lt.mpr h1)⟩ :
    ∃ s, s ≤ e ∧ ∀ u, s ≤ u → u < e → P.d u = true)

lemma BPath.srcL_le (e : ℕ) : P.srcL e ≤ e := by
  classical
  exact (Nat.find_spec (⟨e, le_rfl, fun _ h1 h2 => absurd h2 (not_lt.mpr h1)⟩ :
    ∃ s, s ≤ e ∧ ∀ u, s ≤ u → u < e → P.d u = true)).1

lemma BPath.srcL_run (e : ℕ) : ∀ u, P.srcL e ≤ u → u < e → P.d u = true := by
  classical
  exact (Nat.find_spec (⟨e, le_rfl, fun _ h1 h2 => absurd h2 (not_lt.mpr h1)⟩ :
    ∃ s, s ≤ e ∧ ∀ u, s ≤ u → u < e → P.d u = true)).2

/-- Left of the source the edge points left. -/
lemma BPath.srcL_min (e : ℕ) (h : 0 < P.srcL e) : P.d (P.srcL e - 1) = false := by
  classical
  by_contra hd
  have hd' : P.d (P.srcL e - 1) = true := by simpa using hd
  have hm := Nat.find_min (⟨e, le_rfl, fun _ h1 h2 => absurd h2 (not_lt.mpr h1)⟩ :
    ∃ s, s ≤ e ∧ ∀ u, s ≤ u → u < e → P.d u = true) (m := P.srcL e - 1) (by
      show P.srcL e - 1 < P.srcL e
      omega)
  apply hm
  refine ⟨by have := P.srcL_le e; omega, fun u h1 h2 => ?_⟩
  by_cases hu : u = P.srcL e - 1
  · rw [hu]
    exact hd'
  · exact P.srcL_run e u (by omega) h2

/-- At its source the trek's edge points right (or the source is `e` itself). -/
lemma BPath.d_srcL {e : ℕ} (hde : P.d e = true) : P.d (P.srcL e) = true := by
  rcases Nat.lt_or_ge (P.srcL e) e with h | h
  · exact P.srcL_run e _ le_rfl h
  · rw [le_antisymm (P.srcL_le e) h]
    exact hde

open Classical in
/-- The first edge pointing right at or after `a`. -/
noncomputable def BPath.fT (a : ℕ) : ℕ :=
  if h : ∃ s, a ≤ s ∧ P.d s = true then Nat.find h else a

/-- The first edge pointing right at or after `a < k`. -/
lemma BPath.fT_spec {a : ℕ} (ha : a < P.k) :
    a ≤ P.fT a ∧ P.fT a < P.k ∧ P.d (P.fT a) = true ∧
      ∀ u, a ≤ u → u < P.fT a → P.d u = false := by
  classical
  have h : ∃ s, a ≤ s ∧ P.d s = true := ⟨P.k - 1, by omega, P.last⟩
  have e : P.fT a = Nat.find h := by
    unfold BPath.fT
    rw [dif_pos h]
  rw [e]
  refine ⟨(Nat.find_spec h).1, ?_, (Nat.find_spec h).2, fun u h1 h2 => ?_⟩
  · have := Nat.find_min' h (⟨by omega, P.last⟩ : a ≤ P.k - 1 ∧ P.d (P.k - 1) = true)
    omega
  · have := Nat.find_min h h2
    simp only [not_and] at this
    simpa using this h1

/-- `fT a` is the first right edge: equal to any `s ≥ a` with a right edge and only left
edges between `a` and `s`. -/
lemma BPath.fT_eq {a s : ℕ} (ha : a < P.k) (has : a ≤ s) (hs : P.d s = true)
    (hrun : ∀ u, a ≤ u → u < s → P.d u = false) : P.fT a = s := by
  obtain ⟨h1, -, h3, h4⟩ := P.fT_spec ha
  rcases Nat.lt_trichotomy (P.fT a) s with hlt | heq | hgt
  · have := hrun _ h1 hlt
    rw [h3] at this
    exact absurd this (by decide)
  · exact heq
  · have := h4 s has hgt
    rw [hs] at this
    exact absurd this (by decide)

open Classical in
/-- The left end of the run of left edges before the source of `e`. -/
noncomputable def BPath.left (e : ℕ) : ℕ :=
  Nat.find (⟨P.srcL e, le_rfl, fun _ h1 h2 => absurd h2 (not_lt.mpr h1)⟩ :
    ∃ l, l ≤ P.srcL e ∧ ∀ u, l ≤ u → u < P.srcL e → P.d u = false)

lemma BPath.left_le (e : ℕ) : P.left e ≤ P.srcL e := by
  classical
  exact (Nat.find_spec (⟨P.srcL e, le_rfl, fun _ h1 h2 => absurd h2 (not_lt.mpr h1)⟩ :
    ∃ l, l ≤ P.srcL e ∧ ∀ u, l ≤ u → u < P.srcL e → P.d u = false)).1

lemma BPath.left_run (e : ℕ) : ∀ u, P.left e ≤ u → u < P.srcL e → P.d u = false := by
  classical
  exact (Nat.find_spec (⟨P.srcL e, le_rfl, fun _ h1 h2 => absurd h2 (not_lt.mpr h1)⟩ :
    ∃ l, l ≤ P.srcL e ∧ ∀ u, l ≤ u → u < P.srcL e → P.d u = false)).2

/-- Before the left end the edge points right. -/
lemma BPath.left_min (e : ℕ) (h : 0 < P.left e) : P.d (P.left e - 1) = true := by
  classical
  by_contra hd
  have hd' : P.d (P.left e - 1) = false := by simpa using hd
  have hm := Nat.find_min (⟨P.srcL e, le_rfl, fun _ h1 h2 => absurd h2 (not_lt.mpr h1)⟩ :
    ∃ l, l ≤ P.srcL e ∧ ∀ u, l ≤ u → u < P.srcL e → P.d u = false) (m := P.left e - 1) (by
      show P.left e - 1 < P.left e
      omega)
  apply hm
  refine ⟨by have := P.left_le e; omega, fun u h1 h2 => ?_⟩
  by_cases hu : u = P.left e - 1
  · rw [hu]
    exact hd'
  · exact P.left_run e u (by omega) h2

/-- A positive left end lies before the source. -/
lemma BPath.left_lt (e : ℕ) (h : 0 < P.left e) : P.left e < P.srcL e := by
  classical
  have hs : 0 < P.srcL e := lt_of_lt_of_le h (P.left_le e)
  have := Nat.find_min' (⟨P.srcL e, le_rfl, fun _ h1 h2 => absurd h2 (not_lt.mpr h1)⟩ :
    ∃ l, l ≤ P.srcL e ∧ ∀ u, l ≤ u → u < P.srcL e → P.d u = false)
    (⟨by omega, fun u h1 h2 => by rw [show u = P.srcL e - 1 by omega]; exact P.srcL_min e hs⟩ :
      P.srcL e - 1 ≤ P.srcL e ∧ ∀ u, P.srcL e - 1 ≤ u → u < P.srcL e → P.d u = false)
  show P.left e < P.srcL e
  unfold BPath.left
  omega

/-- **A positive left end is a collider.** -/
lemma BPath.left_isC {e : ℕ} (he : e < P.k) (h : 0 < P.left e) : P.isC (P.left e) := by
  have hl := P.left_lt e h
  have hs := P.srcL_le e
  exact ⟨h, by omega, P.left_min e h, P.left_run e _ le_rfl hl⟩

/-- From the left end, the first right edge is at the source. -/
lemma BPath.fT_left {e : ℕ} (he : e < P.k) (hde : P.d e = true) :
    P.fT (P.left e) = P.srcL e :=
  P.fT_eq (lt_of_le_of_lt ((P.left_le e).trans (P.srcL_le e)) he) (P.left_le e)
    (P.d_srcL hde) (P.left_run e)

/-- From the node after a positive left end, the first right edge is at the source. -/
lemma BPath.fT_left_succ {e : ℕ} (he : e < P.k) (hde : P.d e = true) (h : 0 < P.left e) :
    P.fT (P.left e + 1) = P.srcL e := by
  have hl := P.left_lt e h
  exact P.fT_eq (by have := P.srcL_le e; omega) (by omega) (P.d_srcL hde)
    (fun u h1 h2 => P.left_run e u (by omega) h2)

/-- There is no collider strictly between the left end and `e`. -/
lemma BPath.not_isC_between {e t : ℕ} (h1 : P.left e < t) (h2 : t < e) :
    ¬ P.isC t := by
  rintro ⟨-, -, hd1, hd2⟩
  rcases Nat.lt_or_ge t (P.srcL e) with h | h
  · have := P.left_run e (t - 1) (by omega) (by omega)
    rw [hd1] at this
    exact absurd this (by decide)
  · have := P.srcL_run e t h h2
    rw [hd2] at this
    exact absurd this (by decide)

/-- No position is a collider when its edge points right. -/
lemma BPath.not_isC_of_d {t : ℕ} (h : P.d t = true) : ¬ P.isC t := fun hc => by
  rw [hc.2.2.2] at h
  exact absurd h (by decide)

end treks

/-! ## The bits as sums of noise terms -/

section identities

variable {G : DAG V} {X Y W : Finset V} {w0 : V} (P : BPath G X Y W w0) (U : Finset V)

/-- The value of a coordinate in a full assignment. -/
def pv (p : Assignment (α := fun _ : V => PK V → ZMod 2) (Finset.univ : Finset V))
    (e : V × PK V) : ZMod 2 :=
  p ⟨e.1, Finset.mem_univ _⟩ e.2

/-- The sum of the noise terms of the positions `a, …, b`. -/
def BPath.πs (a b : ℕ) (η : V × PK V → ZMod 2) : ZMod 2 :=
  ∑ u ∈ Finset.Icc a b, η (P.πc u)

/-- A bit is its noise term plus its inputs. -/
lemma pv_eq (p : Assignment (α := fun _ : V => PK V → ZMod 2) (Finset.univ : Finset V))
    (e : V × PK V) :
    pv p e = nmap (chanSpec P U) p e + ∑ e' ∈ P.inp e, pv p e' := by
  unfold nmap pv
  show _ = _ + ∑ e' ∈ P.inp (e.1, e.2), _ + _
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- `Icc a b` is `a` and `Icc (a+1) b`. -/
lemma Icc_insert_bot {a b : ℕ} (h : a ≤ b) :
    Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

/-- **The bit of a position with a right edge** is the sum of the noise terms from the
source of its trek. -/
theorem bit_end (p : Assignment (α := fun _ : V => PK V → ZMod 2) (Finset.univ : Finset V))
    {e : ℕ} (he : e < P.k) (hde : P.d e = true) :
    pv p (P.πc e) = P.πs (P.srcL e) e (nmap (chanSpec P U) p) := by
  have key : ∀ j, ∀ e', P.srcL e + j = e' → e' ≤ e →
      pv p (P.πc e') = P.πs (P.srcL e) e' (nmap (chanSpec P U) p) := by
    intro j
    induction j with
    | zero =>
      intro e' h he'
      rw [Nat.add_zero] at h
      subst h
      rw [pv_eq P U p, P.inp_πc (by omega)]
      have h1 : ¬ (0 < P.srcL e ∧ P.d (P.srcL e - 1) = true) := fun h => by
        rw [P.srcL_min e h.1] at h
        exact absurd h.2 (by decide)
      have h2 : ¬ P.d (P.srcL e) = false := by rw [P.d_srcL hde]; decide
      rw [if_neg h1, if_neg h2, Finset.empty_union, Finset.sum_empty, add_zero]
      unfold BPath.πs
      rw [Finset.Icc_self, Finset.sum_singleton]
    | succ j ih =>
      intro e' h he'
      have hprev := ih (P.srcL e + j) rfl (by omega)
      have hd : P.d (P.srcL e + j) = true := P.srcL_run e _ (by omega) (by omega)
      rw [pv_eq P U p, P.inp_πc (by omega), ← h]
      have h1 : 0 < P.srcL e + (j + 1) ∧ P.d (P.srcL e + (j + 1) - 1) = true :=
        ⟨by omega, by rw [show P.srcL e + (j + 1) - 1 = P.srcL e + j by omega]; exact hd⟩
      have h2 : ¬ P.d (P.srcL e + (j + 1)) = false := by
        rcases Nat.lt_or_ge (P.srcL e + (j + 1)) e with hl | hl
        · rw [P.srcL_run e _ (by omega) hl]; decide
        · rw [show P.srcL e + (j + 1) = e by omega, hde]; decide
      rw [if_pos h1, if_neg h2, Finset.union_empty, Finset.sum_singleton,
        show P.srcL e + (j + 1) - 1 = P.srcL e + j by omega, hprev]
      unfold BPath.πs
      rw [show P.srcL e + (j + 1) = P.srcL e + j + 1 by omega,
        Finset.sum_Icc_succ_top (by omega)]
      ring
  exact key (e - P.srcL e) e (by have := P.srcL_le e; omega) le_rfl

/-- **The bit of the left end of a trek** is the sum of the noise terms up to its source. -/
theorem bit_left (p : Assignment (α := fun _ : V => PK V → ZMod 2) (Finset.univ : Finset V))
    {a : ℕ} (ha : a < P.k) (hleft : a = 0 ∨ P.d (a - 1) = false) :
    pv p (P.πc a) = P.πs a (P.fT a) (nmap (chanSpec P U) p) := by
  obtain ⟨h1, h2, h3, h4⟩ := P.fT_spec ha
  have key : ∀ j, ∀ a', a' + j = P.fT a → a ≤ a' → (a' = 0 ∨ P.d (a' - 1) = false) →
      pv p (P.πc a') = P.πs a' (P.fT a) (nmap (chanSpec P U) p) := by
    intro j
    induction j with
    | zero =>
      intro a' h _ hl
      rw [add_zero] at h
      subst h
      rw [pv_eq P U p, P.inp_πc h2]
      have h1' : ¬ (0 < P.fT a ∧ P.d (P.fT a - 1) = true) := fun h => by
        rcases hl with hl | hl
        · omega
        · rw [hl] at h
          exact absurd h.2 (by decide)
      have h2' : ¬ P.d (P.fT a) = false := by rw [h3]; decide
      rw [if_neg h1', if_neg h2', Finset.empty_union, Finset.sum_empty, add_zero]
      unfold BPath.πs
      rw [Finset.Icc_self, Finset.sum_singleton]
    | succ j ih =>
      intro a' h haa hl
      have hd : P.d a' = false := h4 a' haa (by omega)
      have hnext := ih (a' + 1) (by omega) (by omega) (Or.inr (by simpa using hd))
      rw [pv_eq P U p, P.inp_πc (by omega)]
      have h1' : ¬ (0 < a' ∧ P.d (a' - 1) = true) := fun h => by
        rcases hl with hl | hl
        · omega
        · rw [hl] at h
          exact absurd h.2 (by decide)
      rw [if_neg h1', if_pos hd, Finset.empty_union, Finset.sum_singleton, hnext]
      unfold BPath.πs
      rw [Icc_insert_bot (show a' ≤ P.fT a by omega), Finset.sum_insert (by simp)]
  exact key (P.fT a - a) a (by omega) le_rfl hleft

/-- **The bit of a collider** is its noise term plus the bits of its two neighbours. -/
theorem bit_coll (p : Assignment (α := fun _ : V => PK V → ZMod 2) (Finset.univ : Finset V))
    {t : ℕ} (ht : P.isC t) :
    pv p (P.πc t) = nmap (chanSpec P U) p (P.πc t) + (pv p (P.πc (t - 1)) + pv p (P.πc (t + 1))) := by
  obtain ⟨h0, htk, hd1, hd2⟩ := ht
  rw [pv_eq P U p, P.inp_πc htk, if_pos ⟨h0, hd1⟩, if_pos hd2]
  congr 1
  have hne : P.πc (t - 1) ≠ P.πc (t + 1) := fun h => by
    have := congrArg (fun e : V × PK V => e.2.1.val) h
    rw [P.πc_pos (by have := P.hkn; omega), P.πc_pos (by have := P.hkn; omega)] at this
    omega
  rw [Finset.sum_union (Finset.disjoint_singleton.mpr hne), Finset.sum_singleton,
    Finset.sum_singleton]

/-- **The bit at step `i` of a chain** is the bit of the collider plus the noise terms of
the steps `1, …, i`. -/
theorem bit_chain (p : Assignment (α := fun _ : V => PK V → ZMod 2) (Finset.univ : Finset V))
    {t : ℕ} (ht : P.hasCh t) :
    ∀ i, 0 < i → i ≤ P.m t → pv p (P.cc t i) =
      pv p (P.πc t) + ∑ j ∈ Finset.Icc 1 i, nmap (chanSpec P U) p (P.cc t j) := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro _ him
    rw [pv_eq P U p, P.inp_cc ht (Nat.succ_pos i) him, Finset.sum_singleton,
      show i + 1 - 1 = i by omega]
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      rw [P.cc_zero ht, Finset.Icc_self, Finset.sum_singleton]
      ring
    · rw [ih h (by omega), Finset.sum_Icc_succ_top (by omega)]
      ring

end identities

/-! ## Reading coordinates -/

section reading

variable {I : Type*}

/-- `L` reads only the coordinates in `A`. -/
def RdOn (A : Finset I) (L : (I → ZMod 2) → ZMod 2) : Prop :=
  ∀ η η' : I → ZMod 2, (∀ e ∈ A, η e = η' e) → L η = L η'

lemma RdOn.add {A : Finset I} {L M : (I → ZMod 2) → ZMod 2} (hL : RdOn A L) (hM : RdOn A M) :
    RdOn A (fun η => L η + M η) := fun η η' h => by
  simp only
  rw [hL η η' h, hM η η' h]

lemma RdOn.sum {A : Finset I} {ι : Type*} (T : Finset ι) (g : ι → I) (hg : ∀ x ∈ T, g x ∈ A) :
    RdOn A (fun η => ∑ x ∈ T, η (g x)) := fun _ _ h =>
  Finset.sum_congr rfl fun x hx => h _ (hg x hx)

lemma RdOn.coord {A : Finset I} {e : I} (he : e ∈ A) : RdOn A (fun η => η e) :=
  fun _ _ h => h e he

lemma RdOn.zero {A : Finset I} : RdOn A (fun _ => 0) := fun _ _ _ => rfl

lemma DepOn.ind {A : Finset I} {L : (I → ZMod 2) → ZMod 2} (hL : RdOn A L) (c : ZMod 2) :
    DepOn A (fun η => if L η = c then 1 else 0) := fun η η' h => by
  simp only
  rw [hL η η' h]

lemma DepOn.mul {A : Finset I} {F F' : (I → ZMod 2) → ℝ≥0∞} (hF : DepOn A F)
    (hF' : DepOn A F') : DepOn A (fun η => F η * F' η) := fun η η' h => by
  simp only
  rw [hF η η' h, hF' η η' h]

lemma DepOn.prod {A : Finset I} {ι : Type*} (T : Finset ι) (F : ι → (I → ZMod 2) → ℝ≥0∞)
    (hF : ∀ x ∈ T, DepOn A (F x)) : DepOn A (fun η => ∏ x ∈ T, F x η) := fun η η' h =>
  Finset.prod_congr rfl fun x hx => hF x hx η η' h

lemma DepOn.mono {A B : Finset I} {F : (I → ZMod 2) → ℝ≥0∞} (hF : DepOn A F) (hAB : A ⊆ B) :
    DepOn B F := fun η η' h => hF η η' fun e he => h e (hAB he)

lemma RdOn.mono {A B : Finset I} {L : (I → ZMod 2) → ZMod 2} (hL : RdOn A L) (hAB : A ⊆ B) :
    RdOn B L := fun η η' h => hL η η' fun e he => h e (hAB he)

/-- A weighted sum of a function bounded by `1` is at most `1`. -/
lemma sum_prodW_le [Fintype I] [DecidableEq I] (q : I → PMF (ZMod 2)) (H : (I → ZMod 2) → ℝ≥0∞) (hH : ∀ η, H η ≤ 1) :
    ∑ η, prodW q η * H η ≤ 1 :=
  (Finset.sum_le_sum fun η _ => mul_le_of_le_one_right (by positivity) (hH η)).trans
    (sum_prodW q).le

/-- The weight of `η = 0` on a set `S` is the product of the weights of `0`. -/
lemma sum_prodW_zero_on [Fintype I] [DecidableEq I] (q : I → PMF (ZMod 2)) (S : Finset I) :
    ∑ η, prodW q η * (if ∀ e ∈ S, η e = 0 then 1 else 0) = ∏ e ∈ S, q e 0 := by
  let h : I → ZMod 2 → ℝ≥0∞ := fun i x => q i x * (if i ∈ S then (if x = 0 then 1 else 0) else 1)
  have hη : ∀ η : I → ZMod 2, prodW q η * (if ∀ e ∈ S, η e = 0 then 1 else 0) =
      ∏ i, h i (η i) := by
    intro η
    unfold prodW
    simp only [h]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    by_cases hS : ∀ e ∈ S, η e = 0
    · rw [if_pos hS]
      exact (Finset.prod_eq_one fun e he => if_pos (hS e he)).symm
    · rw [if_neg hS]
      obtain ⟨e, he, hne⟩ : ∃ e ∈ S, η e ≠ 0 := by
        by_contra hc
        exact hS fun e he => by
          by_contra hne
          exact hc ⟨e, he, hne⟩
      exact (Finset.prod_eq_zero he (if_neg hne)).symm
  rw [Finset.sum_congr rfl (fun η _ => hη η), ← Fintype.prod_sum h]
  rw [← Finset.prod_mul_prod_compl S]
  have h1 : ∏ i ∈ Sᶜ, ∑ x, h i x = 1 := Finset.prod_eq_one fun i hi => by
    simp only [h, if_neg (Finset.mem_compl.mp hi), mul_one]
    exact sum_pmf (q i)
  rw [h1, mul_one]
  exact Finset.prod_congr rfl fun i hi => by simp [h, hi]

end reading

/-! ## Forms in the noise terms -/

section forms

variable {G : DAG V} {X Y W : Finset V} {w0 : V} (P : BPath G X Y W w0)

omit [DecidableEq V] in
/-- The coordinates whose position index is below `ℓ`. -/
def below (V : Type*) [Fintype V] (ℓ : ℕ) : Finset (V × PK V) :=
  Finset.univ.filter (fun e => e.2.1.val < ℓ)

omit [DecidableEq V] in
lemma mem_below {e : V × PK V} {ℓ : ℕ} : e ∈ below V ℓ ↔ e.2.1.val < ℓ := by
  simp [below]

lemma BPath.cc_pos {t i : ℕ} (ht : t < Fintype.card V) : (P.cc t i).2.1.val = t := P.fi_val ht

lemma BPath.πc_lev (t : ℕ) : (P.πc t).2.2.val = 0 := P.fi_val P.card_pos

/-- The noise terms of the chain of a collider outside `W`. -/
noncomputable def BPath.chS (t : ℕ) (η : V × PK V → ZMod 2) : ZMod 2 :=
  if P.v t ∈ W then 0 else ∑ j ∈ Finset.Icc 1 (P.m t), η (P.cc t j)

/-- The observation of the collider at `t`, in the noise terms. -/
noncomputable def BPath.oη (t : ℕ) (η : V × PK V → ZMod 2) : ZMod 2 :=
  η (P.πc t) + P.πs (P.srcL (t - 1)) (t - 1) η + P.πs (t + 1) (P.fT (t + 1)) η + P.chS t η

open Classical in
/-- The colliders before `e`. -/
noncomputable def BPath.coll (e : ℕ) : Finset ℕ := (Finset.range e).filter P.isC

/-- The members of `coll e` are colliders. -/
lemma BPath.isC_of_mem_coll {e t : ℕ} (h : t ∈ P.coll e) : P.isC t := by
  classical
  unfold BPath.coll at h
  exact (Finset.mem_filter.mp h).2

/-- The coordinate observed at the collider `t`: the collider itself if it lies in `W`,
else the end of its chain. -/
noncomputable def BPath.obs (t : ℕ) : V × PK V := by
  classical
  exact if P.v t ∈ W then P.πc t else P.cc t (P.m t)

/-- The sums over positions read only positions up to the end. -/
lemma BPath.rd_πs {a b ℓ : ℕ} (hb : b < ℓ) (hbk : b < Fintype.card V) :
    RdOn (below V ℓ) (P.πs a b) :=
  RdOn.sum _ _ fun u hu => mem_below.mpr (by
    rw [P.πc_pos (by have := (Finset.mem_Icc.mp hu).2; omega)]
    exact lt_of_le_of_lt (Finset.mem_Icc.mp hu).2 hb)

/-- The chain sum of `t` reads only coordinates of position `t`. -/
lemma BPath.rd_chS {t ℓ : ℕ} (ht : t < ℓ) (htk : t < Fintype.card V) :
    RdOn (below V ℓ) (P.chS t) := by
  classical
  intro η η' h
  unfold BPath.chS
  split_ifs
  · rfl
  · exact Finset.sum_congr rfl fun j _ => h _ (mem_below.mpr (by rw [P.cc_pos htk]; exact ht))

/-- The first right edge from `a` is at most any later right edge. -/
lemma BPath.fT_le {a s : ℕ} (ha : a < P.k) (has : a ≤ s) (hs : P.d s = true) : P.fT a ≤ s := by
  obtain ⟨-, -, -, h4⟩ := P.fT_spec ha
  by_contra hlt
  have := h4 s has (by omega)
  rw [hs] at this
  exact absurd this (by decide)

/-- The observation of a collider `t` reads only positions before a later right edge. -/
lemma BPath.rd_oη {t ℓ : ℕ} (htl : t + 1 < ℓ) (hℓ : ℓ ≤ P.k)
    (hd : P.d (ℓ - 1) = true) : RdOn (below V ℓ) (P.oη t) := by
  have hkn := P.hkn
  have hf : P.fT (t + 1) ≤ ℓ - 1 := P.fT_le (by omega) (by omega) hd
  unfold BPath.oη
  refine RdOn.add (RdOn.add (RdOn.add (RdOn.coord ?_) ?_) ?_) ?_
  · exact mem_below.mpr (by rw [P.πc_pos (by omega)]; omega)
  · exact P.rd_πs (by omega) (by omega)
  · exact P.rd_πs (by omega) (by omega)
  · exact P.rd_chS (by omega) (by omega)

/-- `πc` is injective on the positions. -/
lemma BPath.πc_inj {u u' : ℕ} (hu : u < Fintype.card V) (hu' : u' < Fintype.card V)
    (h : P.πc u = P.πc u') : u = u' := by
  have := congrArg (fun e : V × PK V => e.2.1.val) h
  rwa [P.πc_pos hu, P.πc_pos hu'] at this

/-- `cc t` is injective on the levels. -/
lemma BPath.cc_inj {t i i' : ℕ} (hi : i < Fintype.card V) (hi' : i' < Fintype.card V)
    (h : P.cc t i = P.cc t i') : i = i' := by
  have := congrArg (fun e : V × PK V => e.2.2.val) h
  simp only [BPath.cc] at this
  rwa [P.fi_val hi, P.fi_val hi'] at this

/-- The sum from the source to a later position, split into the source and the rest. -/
lemma BPath.πs_right {a b : ℕ} (hab : a ≤ b) (hb : b < Fintype.card V)
    (η : V × PK V → ZMod 2) :
    P.πs a b η = η (P.πc a) + ∑ e ∈ (Finset.Ioc a b).image P.πc, η e := by
  unfold BPath.πs
  rw [Finset.sum_image (fun u hu u' hu' h => P.πc_inj (by
      have := (Finset.mem_Ioc.mp (Finset.mem_coe.mp hu)).2; omega)
    (by have := (Finset.mem_Ioc.mp (Finset.mem_coe.mp hu')).2; omega) h),
    ← Finset.add_sum_Ioc_eq_sum_Icc hab]

/-- The sum from a position up to the source, split into the source and the rest. -/
lemma BPath.πs_left {a b : ℕ} (hab : a ≤ b) (hb : b < Fintype.card V)
    (η : V × PK V → ZMod 2) :
    P.πs a b η = η (P.πc b) + ∑ e ∈ (Finset.Ico a b).image P.πc, η e := by
  unfold BPath.πs
  rw [Finset.sum_image (fun u hu u' hu' h => P.πc_inj (by
      have := (Finset.mem_Ico.mp (Finset.mem_coe.mp hu)).2; omega)
    (by have := (Finset.mem_Ico.mp (Finset.mem_coe.mp hu')).2; omega) h),
    ← Finset.sum_Ico_add_eq_sum_Icc hab, add_comm]

open Classical in
/-- The coordinates of the chain of a collider outside `W`. -/
noncomputable def BPath.chSet (t : ℕ) : Finset (V × PK V) :=
  if P.v t ∈ W then ∅ else (Finset.Icc 1 (P.m t)).image (P.cc t)

/-- The chain sum is the sum over the chain coordinates. -/
lemma BPath.chS_eq {t : ℕ} (ht : P.hasCh t ∨ P.v t ∈ W) (η : V × PK V → ZMod 2) :
    P.chS t η = ∑ e ∈ P.chSet t, η e := by
  classical
  unfold BPath.chS BPath.chSet
  by_cases hW : P.v t ∈ W
  · rw [if_pos hW, if_pos hW, Finset.sum_empty]
  · rw [if_neg hW, if_neg hW]
    have hc : P.hasCh t := ht.resolve_right hW
    have hm := (P.chain t hc.1.2.1 hc.1.1 hc.1.2.2.1 hc.1.2.2.2 hc.2).2.1
    rw [Finset.sum_image (fun i hi i' hi' h => P.cc_inj (by
      have := (Finset.mem_Icc.mp (Finset.mem_coe.mp hi)).2; omega)
      (by have := (Finset.mem_Icc.mp (Finset.mem_coe.mp hi')).2; omega) h)]

end forms

end Idc
