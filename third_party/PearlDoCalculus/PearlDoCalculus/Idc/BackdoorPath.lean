/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Idc.Maximal

/-!
# The back-door path of a node that cannot be moved

Case 2 of the completeness of IDC (`docs/design-idc.md`, "Part B, step 3", step 4) feeds a
switch at a node `W0 ∈ W` through a *path channel* along a back-door path from `W0` to
`Y`. This file extracts that path from the hypothesis that `W0` is not movable, in a
positional form that the channel can be built on (`BPath`).

**The path.** `¬ Movable G X Y ∅ W W0` says that `Y` and `W0` are not d-separated by
`Z = X ∪ (W ∖ {W0})` in `G'`, the graph `G` without the edges into `X` and out of `W0`.
So there is an open path from some `y₀ ∈ Y` to `W0` in `G'`. Its nodes are `v 0 = y₀`, …,
`v k = W0`, and `d t` says whether the edge between `v t` and `v (t+1)` points forward
(`v t → v (t+1)`) or backward. Every interior non-collider is outside `Z`, and every
interior collider has a descendant in `Z` in `G'`.

**What follows.** The last edge points into `W0` (`W0` has no edge out in `G'`). No node
of the path lies in `X` (an interior collider has an edge in, and edges into `X` are cut).
A node of the path other than `W0` lies in `W` only if it is a collider. For a collider
`v t` outside `W`, a directed path in `G'` leads to `Z`; it ends in `W ∖ {W0}`, because
edges into `X` are cut, and is stopped at its first node in `W` (the *chain* `ch t`, of
length `m t`). A directed path has strictly increasing ranks, so the path and the chains
are shorter than `|V|`.

**How the proof goes.** A walk is turned into positions by `wv` and `wd`, by recursion on
the walk; the walk is a path, so `wv` is injective (`wv_inj`). Openness is read position
by position by induction on the walk, following the definition of `Walk.blockedAux`
(`open_pos`). A descendant gives a directed walk as a function on `ℕ`
(`exists_dpath`), cut at its first node in `W` with `Nat.find`.

**Main results.** `Idc.wv`, `Idc.wd`, `Idc.open_pos`, `Idc.BPath`, `Idc.exists_bpath`.
-/

@[expose] public section

open PearlDoCalculus DAG DoCalculus

namespace Idc

variable {V : Type*} [DecidableEq V] [Fintype V]

/-! ## Walks as positions -/

section positions

variable {G : DAG V}

/-- The node at position `t` of a walk (the end node from `t = length` on). -/
def wv : {a b : V} → Walk G a b → ℕ → V
  | a, _, .nil _, _ => a
  | a, _, .fwd _ _, 0 => a
  | _, _, .fwd _ rest, t + 1 => wv rest t
  | a, _, .bwd _ _, 0 => a
  | _, _, .bwd _ rest, t + 1 => wv rest t

/-- The direction of the edge after position `t`: `true` for `v t → v (t+1)`. -/
def wd : {a b : V} → Walk G a b → ℕ → Bool
  | _, _, .nil _, _ => true
  | _, _, .fwd _ _, 0 => true
  | _, _, .fwd _ rest, t + 1 => wd rest t
  | _, _, .bwd _ _, 0 => false
  | _, _, .bwd _ rest, t + 1 => wd rest t

/-- Position `0` is the start. -/
lemma wv_zero {a b : V} (p : Walk G a b) : wv p 0 = a := by
  cases p <;> rfl

/-- Position `length` is the end. -/
lemma wv_length {a b : V} (p : Walk G a b) : wv p p.length = b := by
  induction p with
  | nil v => rfl
  | fwd e rest ih => exact ih
  | bwd e rest ih => exact ih

/-- **The edges of a walk**, position by position. -/
lemma wv_edge {a b : V} (p : Walk G a b) :
    ∀ t < p.length, (wd p t = true → G.edge (wv p t) (wv p (t + 1))) ∧
      (wd p t = false → G.edge (wv p (t + 1)) (wv p t)) := by
  induction p with
  | nil v => intro t ht; exact absurd ht (Nat.not_lt_zero t)
  | fwd e rest ih =>
    intro t ht
    cases t with
    | zero =>
      refine ⟨fun _ => ?_, fun h => absurd h (by simp [wd])⟩
      show G.edge (wv (Walk.fwd e rest) 0) (wv rest 0)
      rw [wv_zero rest]
      exact e
    | succ t => exact ih t (Nat.lt_of_succ_lt_succ ht)
  | bwd e rest ih =>
    intro t ht
    cases t with
    | zero =>
      refine ⟨fun h => absurd h (by simp [wd]), fun _ => ?_⟩
      show G.edge (wv rest 0) (wv (Walk.bwd e rest) 0)
      rw [wv_zero rest]
      exact e
    | succ t => exact ih t (Nat.lt_of_succ_lt_succ ht)

/-- The node at a position up to the length lies on the walk. -/
lemma wv_mem {a b : V} (p : Walk G a b) : ∀ t ≤ p.length, wv p t ∈ p.support := by
  induction p with
  | nil v => intro t _; simp [wv, Walk.support]
  | fwd e rest ih =>
    intro t ht
    cases t with
    | zero => simp [wv, Walk.support]
    | succ t =>
      exact List.mem_cons_of_mem _ (ih t (Nat.le_of_succ_le_succ ht))
  | bwd e rest ih =>
    intro t ht
    cases t with
    | zero => simp [wv, Walk.support]
    | succ t =>
      exact List.mem_cons_of_mem _ (ih t (Nat.le_of_succ_le_succ ht))

omit [DecidableEq V] [Fintype V] in
/-- The step of injectivity: a path through `x` does not visit `x` again. -/
lemma wv_inj_step {x : V} {l : List V} (hx : x ∉ l) (f : ℕ → V) (hf : f 0 = x)
    (hmem : ∀ t ≤ l.length - 1, f (t + 1) ∈ l) (n : ℕ) (hn : n ≤ l.length - 1)
    (ih : ∀ i ≤ n, ∀ j ≤ n, f (i + 1) = f (j + 1) → i = j) :
    ∀ i ≤ n + 1, ∀ j ≤ n + 1, f i = f j → i = j := by
  intro i hi j hj h
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      exfalso
      exact hx (by rw [← hf, h]; exact hmem j (by omega))
  | succ i =>
    cases j with
    | zero =>
      exfalso
      exact hx (by rw [← hf, ← h]; exact hmem i (by omega))
    | succ j => exact congrArg Nat.succ (ih i (by omega) j (by omega) h)

/-- **On a path the positions are injective.** -/
lemma wv_inj {a b : V} (p : Walk G a b) (hp : p.IsPath) :
    ∀ i ≤ p.length, ∀ j ≤ p.length, wv p i = wv p j → i = j := by
  induction p with
  | nil v => intro i hi j hj _; simp [Walk.length] at hi hj; omega
  | @fwd x y z e rest ih =>
    have hnd : (x :: rest.support).Nodup := hp
    have hlen : rest.support.length - 1 = rest.length := by
      rw [Walk.length_support]; omega
    exact wv_inj_step (List.nodup_cons.mp hnd).1 (wv (Walk.fwd e rest)) rfl
      (fun t ht => wv_mem rest t (by omega)) rest.length (by omega)
      (ih (List.nodup_cons.mp hnd).2)
  | @bwd x y z e rest ih =>
    have hnd : (x :: rest.support).Nodup := hp
    have hlen : rest.support.length - 1 = rest.length := by
      rw [Walk.length_support]; omega
    exact wv_inj_step (List.nodup_cons.mp hnd).1 (wv (Walk.bwd e rest)) rfl
      (fun t ht => wv_mem rest t (by omega)) rest.length (by omega)
      (ih (List.nodup_cons.mp hnd).2)

/-- Whether the step into a walk was forward. -/
def incF : Incoming → Bool
  | .fwd => true
  | _ => false

/-- The condition of openness at an interior position: a collider has a descendant in
`Z`, a non-collider is outside `Z`. -/
def OpenAt (G : DAG V) (Z : Finset V) (c : Bool) (m : V) : Prop :=
  (c = true → ∃ z ∈ Z, G.Reaches m z) ∧ (c = false → m ∉ Z)

/-- **Openness, position by position**, generalized over the direction of the step into
the walk. -/
lemma open_aux (Z : Finset V) {a b : V} (p : Walk G a b) :
    ∀ inc : Incoming, ¬ Walk.blockedAux Z inc p →
      (∀ t, 0 < t → t < p.length →
        OpenAt G Z (wd p (t - 1) && !wd p t) (wv p t)) ∧
      (inc ≠ .start → 0 < p.length →
        OpenAt G Z (incF inc && !wd p 0) (wv p 0)) := by
  induction p with
  | nil v => intro inc _; exact ⟨fun t _ ht => absurd ht (Nat.not_lt_zero t),
      fun _ ht => absurd ht (Nat.lt_irrefl 0)⟩
  | @fwd x y z e rest ih =>
    intro inc h
    have hrest : ¬ Walk.blockedAux Z .fwd rest := by
      cases inc <;> simp only [Walk.blockedAux, not_or] at h ⊢ <;> tauto
    obtain ⟨hi, h0⟩ := ih .fwd hrest
    refine ⟨fun t ht0 ht => ?_, fun hinc _ => ?_⟩
    · cases t with
      | zero => exact absurd ht0 (Nat.lt_irrefl 0)
      | succ t =>
        cases t with
        | zero =>
          by_cases hl : 0 < rest.length
          · exact h0 (by simp) hl
          · simp [Walk.length] at ht
            omega
        | succ t =>
          have := hi (t + 1) (Nat.succ_pos t) (by simp [Walk.length] at ht; omega)
          simpa [wd, wv] using this
    · have hx : x ∉ Z := by
        cases inc
        · exact absurd rfl hinc
        · simp only [Walk.blockedAux, not_or] at h; exact h.1
        · simp only [Walk.blockedAux, not_or] at h; exact h.1
      exact ⟨fun hc => by simp [wd, incF] at hc, fun _ => hx⟩
  | @bwd x y z e rest ih =>
    intro inc h
    have hrest : ¬ Walk.blockedAux Z .bwd rest := by
      cases inc <;> simp only [Walk.blockedAux, not_or] at h ⊢ <;> tauto
    obtain ⟨hi, h0⟩ := ih .bwd hrest
    refine ⟨fun t ht0 ht => ?_, fun hinc _ => ?_⟩
    · cases t with
      | zero => exact absurd ht0 (Nat.lt_irrefl 0)
      | succ t =>
        cases t with
        | zero =>
          by_cases hl : 0 < rest.length
          · have := h0 (by simp) hl
            simpa [wd, wv, incF] using this
          · simp [Walk.length] at ht
            omega
        | succ t =>
          have := hi (t + 1) (Nat.succ_pos t) (by simp [Walk.length] at ht; omega)
          simpa [wd, wv] using this
    · cases inc with
      | start => exact absurd rfl hinc
      | fwd =>
        simp only [Walk.blockedAux, not_or, not_forall, not_not] at h
        obtain ⟨⟨z, hz, hr⟩, -⟩ := h
        exact ⟨fun _ => ⟨z, hz, hr⟩, fun hc => by simp [wd, incF] at hc⟩
      | bwd =>
        simp only [Walk.blockedAux, not_or] at h
        exact ⟨fun hc => by simp [wd, incF] at hc, fun _ => h.1⟩

/-- **An open walk, position by position**: every interior collider has a descendant in
`Z`, every interior non-collider is outside `Z`. -/
theorem open_pos (Z : Finset V) {a b : V} (p : Walk G a b) (h : ¬ Walk.Blocked Z p) :
    ∀ t, 0 < t → t < p.length → OpenAt G Z (wd p (t - 1) && !wd p t) (wv p t) :=
  (open_aux Z p .start h).1

/-- A descendant is reached along a directed walk, given as a function on `ℕ`. -/
lemma exists_dpath {a b : V} (h : G.Reaches a b) :
    ∃ (m : ℕ) (f : ℕ → V), f 0 = a ∧ f m = b ∧ ∀ i < m, G.edge (f i) (f (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => b, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | head e _ ih =>
    obtain ⟨m, f, h0, hm, he⟩ := ih
    refine ⟨m + 1, fun i => if i = 0 then _ else f (i - 1), rfl, by simpa using hm,
      fun i hi => ?_⟩
    cases i with
    | zero => simpa [h0] using e
    | succ i => simpa using he i (by omega)

/-- Along a directed walk the ranks increase strictly, so its nodes are distinct. -/
lemma dpath_inj {f : ℕ → V} {m : ℕ} (he : ∀ i < m, G.edge (f i) (f (i + 1))) :
    ∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j := by
  have hr : ∀ i j, i < j → j ≤ m → G.rank (f i) < G.rank (f j) := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      have hstep := G.rank_strict_mono _ _ (he j (by omega))
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
      · exact (ih h (by omega)).trans hstep
      · rw [h]
        exact hstep
  intro i hi j hj h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := hr i j hlt hj
    rw [h] at this
    exact lt_irrefl _ this
  · have := hr j i hlt hi
    rw [h] at this
    exact lt_irrefl _ this

/-- An injective function on `[0, m]` has `m < |V|`. -/
lemma lt_card_of_inj {f : ℕ → V} {m : ℕ} (h : ∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j) :
    m < Fintype.card V := by
  have hinj : Set.InjOn f (Finset.range (m + 1) : Set ℕ) := fun i hi j hj hij =>
    h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) j
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hij
  have := Finset.card_le_univ ((Finset.range (m + 1)).image f)
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
  omega

end positions

/-! ## The back-door path -/

/-- **A back-door path in positional form**, from `v 0 ∈ Y` to `v k = W0`, with a chain
`ch t` of length `m t` from every collider `v t` outside `W` into `W`. The edges are those
of `G`; they come from `G` without the edges into `X` and out of `W0`. -/
structure BPath (G : DAG V) (X Y W : Finset V) (w0 : V) where
  k : ℕ
  v : ℕ → V
  d : ℕ → Bool
  m : ℕ → ℕ
  ch : ℕ → ℕ → V
  hk : 0 < k
  hkn : k < Fintype.card V
  start : v 0 ∈ Y
  stop : v k = w0
  inj : ∀ i ≤ k, ∀ j ≤ k, v i = v j → i = j
  fwd : ∀ t < k, d t = true → G.edge (v t) (v (t + 1))
  bwd : ∀ t < k, d t = false → G.edge (v (t + 1)) (v t)
  last : d (k - 1) = true
  notX : ∀ t ≤ k, v t ∉ X
  W_coll : ∀ t < k, v t ∈ W → 0 < t ∧ d (t - 1) = true ∧ d t = false
  chain : ∀ t < k, 0 < t → d (t - 1) = true → d t = false → v t ∉ W →
    0 < m t ∧ m t < Fintype.card V ∧ ch t 0 = v t ∧
      (∀ i < m t, G.edge (ch t i) (ch t (i + 1))) ∧ ch t (m t) ∈ W ∧
      (∀ i < m t, ch t i ∉ W) ∧ (∀ i ≤ m t, ch t i ∉ X)

/-- An edge of `G` without the edges into `X` and out of `w0`. -/
lemma edge_cut {G : DAG V} {X : Finset V} {w0 u v : V}
    (h : (cutOut (cutIn G X) {w0}).edge u v) : G.edge u v ∧ v ∉ X ∧ u ≠ w0 := by
  have h' : (G.edge u v ∧ v ∉ X) ∧ u ∉ ({w0} : Finset V) := h
  exact ⟨h'.1.1, h'.1.2, fun e => h'.2 (Finset.mem_singleton.mpr e)⟩

/-- The chain of a collider outside `W`: a directed path in `G'` into `W`, stopped at its
first node there, with all its nodes outside `X`. -/
lemma exists_chain (G : DAG V) (X W : Finset V) (w0 : V)
    {c : V} (hcX : c ∉ X) (hcW : c ∉ W)
    (hr : ∃ z ∈ X ∪ (W \ {w0}), (cutOut (cutIn G X) {w0}).Reaches c z) :
    ∃ (m : ℕ) (f : ℕ → V), 0 < m ∧ m < Fintype.card V ∧ f 0 = c ∧
      (∀ i < m, G.edge (f i) (f (i + 1))) ∧ f m ∈ W ∧ (∀ i < m, f i ∉ W) ∧
      (∀ i ≤ m, f i ∉ X) := by
  classical
  obtain ⟨z, hz, hrz⟩ := hr
  obtain ⟨n, f, hf0, hfn, hfe⟩ := exists_dpath hrz
  have hin : ∀ i, 0 < i → i ≤ n → f i ∉ X := fun i hi hin => by
    have e := hfe (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at e
    exact (edge_cut e).2.1
  have hzW : f n ∈ W := by
    rw [hfn]
    rcases Finset.mem_union.mp hz with hzX | hzW
    · exfalso
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · rw [h0, hf0] at hfn
          exact absurd (hfn ▸ hzX) hcX
        · exact h0
      exact hin n hn le_rfl (hfn ▸ hzX)
    · exact (Finset.mem_sdiff.mp hzW).1
  have hex : ∃ i, f i ∈ W := ⟨n, hzW⟩
  let j := Nat.find hex
  have hjn : j ≤ n := Nat.find_min' hex hzW
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · have := Nat.find_spec hex
      rw [show Nat.find hex = 0 from h, hf0] at this
      exact absurd this hcW
    · exact h
  have hedge : ∀ i < j, G.edge (f i) (f (i + 1)) := fun i hi => (edge_cut (hfe i (by omega))).1
  refine ⟨j, f, hj0, lt_card_of_inj (dpath_inj hedge), hf0, hedge, Nat.find_spec hex,
    fun i hi => Nat.find_min hex hi, fun i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with h | h
  · rw [h, hf0]
    exact hcX
  · exact hin i h (by omega)

/-- **The back-door path exists.** If `W0 ∈ W` is not movable, there is a back-door path
from some node of `Y` to `W0` with its chains, in positional form. -/
theorem exists_bpath (G : DAG V) (X Y W : Finset V) {w0 : V} (hw0 : w0 ∈ W)
    (hYX : Disjoint Y X) (hYW : Disjoint Y W) (hXW : Disjoint X W)
    (hmov : ¬ Movable G X Y ∅ W w0) : Nonempty (BPath G X Y W w0) := by
  classical
  have hsep : ¬ SetSound.DSeparatedSet (cutOut (cutIn G X) {w0}) (X ∪ (W \ {w0})) Y {w0} := by
    intro h
    apply hmov
    refine ⟨hw0, ?_⟩
    simpa only [Finset.union_empty] using h
  unfold SetSound.DSeparatedSet at hsep
  simp only [Finset.mem_singleton, forall_eq, not_forall] at hsep
  obtain ⟨y0, hy0, hnd⟩ := hsep
  unfold DSeparatedPath at hnd
  simp only [not_forall] at hnd
  obtain ⟨p, hp, hopen⟩ := hnd
  let G' := cutOut (cutIn G X) {w0}
  let Z := X ∪ (W \ {w0})
  have hop := open_pos Z p hopen
  have hedge := wv_edge p
  have hinj := wv_inj p hp
  have hk : 0 < p.length := by
    rcases Nat.eq_zero_or_pos p.length with h | h
    · have e := wv_length p
      rw [h, wv_zero] at e
      exact absurd (e ▸ hy0) (Finset.disjoint_left.mp hYW · hw0)
    · exact h
  have hlast : wd p (p.length - 1) = true := by
    by_contra hf
    have e := (hedge (p.length - 1) (by omega)).2 (by simpa using hf)
    rw [show p.length - 1 + 1 = p.length by omega, wv_length] at e
    exact (edge_cut e).2.2 rfl
  -- an interior position is a collider or lies outside `Z`
  have hcoll : ∀ t, 0 < t → t < p.length → (wd p (t - 1) = true ∧ wd p t = false) ∨
      wv p t ∉ Z := by
    intro t h0 ht
    by_cases hc : wd p (t - 1) = true ∧ wd p t = false
    · exact Or.inl hc
    · right
      refine (hop t h0 ht).2 ?_
      cases h1 : wd p (t - 1) <;> cases h2 : wd p t <;> simp_all
  have hnotX : ∀ t ≤ p.length, wv p t ∉ X := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, wv_zero]
      exact Finset.disjoint_left.mp hYX hy0
    rcases Nat.lt_or_ge t p.length with hlt | hge
    · rcases hcoll t h0 hlt with hc | hc
      · have e := (hedge (t - 1) (by omega)).1 hc.1
        rw [show t - 1 + 1 = t by omega] at e
        exact (edge_cut e).2.1
      · exact fun hx => hc (Finset.mem_union_left _ hx)
    · rw [show t = p.length by omega, wv_length]
      exact Finset.disjoint_right.mp hXW hw0
  have hWc : ∀ t < p.length, wv p t ∈ W → 0 < t ∧ wd p (t - 1) = true ∧ wd p t = false := by
    intro t ht hw
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, wv_zero] at hw
      exact absurd hw (Finset.disjoint_left.mp hYW hy0)
    rcases hcoll t h0 ht with hc | hc
    · exact ⟨h0, hc⟩
    · exfalso
      have hne : wv p t ≠ w0 := by
        intro e
        have := hinj t ht.le p.length le_rfl (e.trans (wv_length p).symm)
        omega
      exact hc (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, by simpa using hne⟩))
  -- the chains
  have hch : ∀ t, ∃ (mt : ℕ) (f : ℕ → V), t < p.length → 0 < t → wd p (t - 1) = true →
      wd p t = false → wv p t ∉ W →
      0 < mt ∧ mt < Fintype.card V ∧ f 0 = wv p t ∧
        (∀ i < mt, G.edge (f i) (f (i + 1))) ∧ f mt ∈ W ∧ (∀ i < mt, f i ∉ W) ∧
        (∀ i ≤ mt, f i ∉ X) := by
    intro t
    by_cases hc : t < p.length ∧ 0 < t ∧ wd p (t - 1) = true ∧ wd p t = false ∧ wv p t ∉ W
    · obtain ⟨ht, h0, h1, h2, hw⟩ := hc
      have hr := (hop t h0 ht).1 (by simp [h1, h2])
      obtain ⟨mt, f, hf⟩ := exists_chain G X W w0 (hnotX t ht.le) hw hr
      exact ⟨mt, f, fun _ _ _ _ _ => hf⟩
    · exact ⟨0, fun _ => w0, fun ht h0 h1 h2 hw => absurd ⟨ht, h0, h1, h2, hw⟩ hc⟩
  choose mf chf hchf using hch
  exact ⟨{
    k := p.length
    v := wv p
    d := wd p
    m := mf
    ch := chf
    hk := hk
    hkn := lt_card_of_inj hinj
    start := by rw [wv_zero]; exact hy0
    stop := wv_length p
    inj := hinj
    fwd := fun t ht hd => (edge_cut ((hedge t ht).1 hd)).1
    bwd := fun t ht hd => (edge_cut ((hedge t ht).2 hd)).1
    last := hlast
    notX := hnotX
    W_coll := hWc
    chain := fun t ht h0 h1 h2 hw => hchf t ht h0 h1 h2 hw }⟩

end Idc
