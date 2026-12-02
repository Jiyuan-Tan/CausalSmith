/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.DoCalc.Identify

/-!
# The steps of IDENTIFY as computed expressions

`DoCalc.docalc_complete` shows that an identifiable effect derives an observed expression
without `do`, but it builds that expression inside a proof, with choices that do not
compute (`docs/design-formula.md`). This file computes the expressions of the
`block` and `anc` steps and of a whole run of IDENTIFY. It proves that each computed
expression is the one the corresponding derivation reaches.

**The choice.** The block step of `DoCalc.Derives.block_step` removes a vertex of `T ∖ U`
with no child in `T ∖ U`, which the proof gets from `DoCalc.exists_childless`. Here
`childless G U T` takes the largest such vertex in a linear order on `V`. The order is used
only through `Finset.max'`, which needs no `DecidableEq`, so the `Finset` operations keep
the instance `DecidableEq V` of the existing definitions.

**The expressions.** All recursions are structural on a fuel argument, as in
`IdAlgo.identifyN`, so `#eval` and `decide` run them.

* `blockN G U S n T` is Tian's formula for `Q[T ∩ S]` in `Q[T]`. For a childless `m` it
  is the expression for `T ∖ {m}` with `Σ_m Q[T]` substituted for `Q[T ∖ {m}]`, times
  `Q[T] / Σ_m Q[T]` when `m ∈ S`. It is `1` when `T ∖ U = ∅`. `blockExpr G U T S` uses the
  fuel `|T ∖ U|`.
* `identN G U n T C` follows `IdAlgo.identifyN`. With `A = ancIn G T C`: if `A = C`, the
  `anc` step `Σ_{(T ∖ A) ∖ U} Q[T]`; otherwise the expression for `C` from
  `T' = ccIn G U A C`, with the block expression of `Q[T']` in `Q[A]` substituted, and then
  the `anc` expression of `Q[A]` in `Q[T]`.
* `topExpr G U C` follows `IdAlgo.identifyTop`: the block step from `V` to
  `ccIn G U V C`, then the run.

**The specifications.** With the latents as roots:

* `blockN_spec`: for `S` closed in `T` and enough fuel, `Q[T ∩ S]` derives `blockN`, an
  expression over observed variables whose only `prob` term is `Q[T]`. The proof is that
  of `Derives.block_step`, with the chosen vertex.
* `identN_spec`: if `identifyN G U n T C = true`, then `Q[C]` derives `identN`, an
  expression in `Q[T]`. The proof follows `IdAlgo.identifyN_sound`, with
  `Derives.anc_step`, `blockN_spec` and `Derives.substProb` in place of the constructors
  of `IdentifyDerives`.
* `topExpr_spec`: if `identifyTop G U C = true`, then `Q[C]` derives `topExpr G U C`, an
  expression without `do` over observed variables.

**Main results.** `Formula.childless`, `Formula.blockN`, `Formula.blockExpr`,
`Formula.identN`, `Formula.topExpr`, `Formula.blockN_spec`, `Formula.identN_spec`,
`Formula.topExpr_spec`.
-/

@[expose] public section

open PearlDoCalculus DAG DoCalculus DoCalc IdAlgo Identification.CFactor

namespace Formula

variable {V : Type*} [Fintype V] [LinearOrder V] [DecidableEq V]

/-! ## The childless vertex -/

/-- The largest vertex of `T ∖ U`, in the order of `V`, with no child in `T ∖ U`; `none`
if there is none. -/
def childless (G : DAG V) (U T : Finset V) : Option V :=
  if h : ((T \ U).filter fun m => ∀ v ∈ T \ U, ¬ G.edge m v).Nonempty then
    some (Finset.max' _ h)
  else none

/-- The chosen vertex lies in `T ∖ U` and has no child there. -/
lemma childless_some {G : DAG V} {U T : Finset V} {m : V} (h : childless G U T = some m) :
    m ∈ T \ U ∧ ∀ v ∈ T \ U, ¬ G.edge m v := by
  unfold childless at h
  split_ifs at h with hne
  obtain rfl := Option.some.inj h
  exact Finset.mem_filter.mp (Finset.max'_mem _ hne)

/-- There is no childless vertex only when `T ∖ U` is empty. -/
lemma childless_none {G : DAG V} {U T : Finset V} (h : childless G U T = none) :
    T \ U = ∅ := by
  unfold childless at h
  split_ifs at h with hne
  refine Finset.eq_empty_of_forall_notMem fun v hv => hne ?_
  obtain ⟨m, hm, hmax⟩ := exists_childless G ⟨v, hv⟩
  exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmax⟩⟩

/-! ## The block step -/

/-- **Tian's formula for `Q[T ∩ S]` in `Q[T]`**, with fuel `n`: remove a childless vertex
`m` of `T ∖ U` and substitute `Σ_m Q[T]` for `Q[T ∖ {m}]`; when `m ∈ S`, multiply by
`Q[T] / Σ_m Q[T]`. -/
def blockN (G : DAG V) (U S : Finset V) : ℕ → Finset V → Expr V
  | 0, _ => .one
  | n + 1, T =>
    match childless G U T with
    | none => .one
    | some m =>
      if m ∈ S then
        .mul (.div (qExpr U T) (.sum {m} (qExpr U T)))
          ((blockN G U S n (T.erase m)).substProb (.sum {m} (qExpr U T)))
      else (blockN G U S n (T.erase m)).substProb (.sum {m} (qExpr U T))

/-- **The block expression** of `Q[T ∩ S]` in `Q[T]`, with enough fuel. -/
def blockExpr (G : DAG V) (U T S : Finset V) : Expr V := blockN G U S (T \ U).card T

variable {G : DAG V} {U : Finset V}

/-- **The block expression is derivable.** If the latents are roots, `S` is closed in `T`
and the fuel is at least `|T ∖ U|`, then `Q[T ∩ S]` derives `blockN G U S n T`, an
expression over observed variables whose only `prob` term is `Q[T]`. -/
theorem blockN_spec (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (S : Finset V) :
    ∀ (n : ℕ) (T : Finset V), (T \ U).card ≤ n →
      (∀ u ∈ U, ∀ v ∈ T, G.edge u v → (u ∈ S ↔ v ∈ S)) →
      (blockN G U S n T).OnlyProb (qExpr U T) ∧ (blockN G U S n T).vars ⊆ Uᶜ ∧
        Derives G U (qExpr U (T ∩ S)) (blockN G U S n T) := by
  -- with no observed vertex, `Q[T ∩ S] = 1`
  have hempty : ∀ T : Finset V, T \ U = ∅ →
      Derives G U (qExpr U (T ∩ S)) .one := fun T hT =>
    Derives.qExpr_of_empty (Finset.subset_empty.mp
      (hT ▸ Finset.sdiff_subset_sdiff Finset.inter_subset_left (Finset.Subset.refl U)))
  intro n
  induction n with
  | zero =>
    intro T hn _
    exact ⟨trivial, Finset.empty_subset _, hempty T (Finset.card_eq_zero.mp (Nat.le_zero.mp hn))⟩
  | succ n ih =>
    intro T hn hcl
    rcases hc : childless G U T with _ | m
    · simp only [blockN, hc]
      exact ⟨trivial, Finset.empty_subset _, hempty T (childless_none hc)⟩
    · obtain ⟨hm, hmax⟩ := childless_some hc
      have hlt : (T.erase m \ U).card ≤ n := by
        have := Finset.card_erase_lt_of_mem hm
        rw [← Finset.erase_sdiff_comm] at this
        omega
      have hcl' : ∀ u ∈ U, ∀ v ∈ T.erase m, G.edge u v → (u ∈ S ↔ v ∈ S) :=
        fun u hu v hv e => hcl u hu v (Finset.mem_of_mem_erase hv) e
      obtain ⟨hE', hvE', hd'⟩ := ih (T.erase m) hlt hcl'
      -- substitute `Q[T ∖ {m}] = Σ_m Q[T]`
      have hR : Derives G U (qExpr U (T.erase m)) (.sum {m} (qExpr U T)) :=
        Derives.qExpr_erase hroot hm hmax
      have hRO : (Expr.sum {m} (qExpr U T)).OnlyProb (qExpr U T) := rfl
      have hRv : (Expr.sum {m} (qExpr U T)).vars ⊆ Uᶜ :=
        Finset.union_subset (Finset.singleton_subset_iff.mpr
          (Finset.mem_compl.mpr (Finset.mem_sdiff.mp hm).2)) (vars_qExpr_subset U T)
      have hE''v : ((blockN G U S n (T.erase m)).substProb (.sum {m} (qExpr U T))).vars ⊆ Uᶜ :=
        (Expr.vars_substProb_subset _ _).trans (Finset.union_subset hvE' hRv)
      have hd'' := Derives.trans hd' (Derives.substProb hR hE')
      simp only [blockN, hc]
      by_cases hmS : m ∈ S
      · rw [if_pos hmS]
        refine ⟨⟨⟨rfl, hRO⟩, Expr.onlyProb_substProb hRO _⟩,
          Finset.union_subset (Finset.union_subset (vars_qExpr_subset U T) hRv) hE''v, ?_⟩
        exact Derives.trans (Derives.qExpr_inter_split hroot hcl hm hmS hmax)
          (Derives.mul (Derives.trans (Derives.prob_split_ratio hroot hm hmax)
            (Derives.div (Derives.refl _) hR)) hd'')
      · rw [if_neg hmS]
        have hTS : T.erase m ∩ S = T ∩ S := by
          rw [Finset.erase_inter, Finset.erase_eq_of_notMem
            (fun h => hmS (Finset.mem_inter.mp h).2)]
        exact ⟨Expr.onlyProb_substProb hRO _, hE''v, hTS ▸ hd''⟩

/-- **The block expression is derivable**, with its own fuel (`blockN_spec`). -/
theorem blockExpr_spec (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {T S : Finset V}
    (hcl : ∀ u ∈ U, ∀ v ∈ T, G.edge u v → (u ∈ S ↔ v ∈ S)) :
    (blockExpr G U T S).OnlyProb (qExpr U T) ∧ (blockExpr G U T S).vars ⊆ Uᶜ ∧
      Derives G U (qExpr U (T ∩ S)) (blockExpr G U T S) :=
  blockN_spec hroot S _ T le_rfl hcl

/-! ## A run of IDENTIFY -/

/-- **A run of IDENTIFY as an expression**, with fuel `n`, following `IdAlgo.identifyN`:
the expression for `Q[C]` in `Q[T]`. -/
def identN (G : DAG V) (U : Finset V) : ℕ → Finset V → Finset V → Expr V
  | 0, _, _ => .one
  | n + 1, T, C =>
    if ancIn G T C = C then .sum ((T \ ancIn G T C) \ U) (qExpr U T)
    else ((identN G U n (ccIn G U (ancIn G T C) C) C).substProb
        (blockExpr G U (ancIn G T C) (ccIn G U (ancIn G T C) C))).substProb
        (.sum ((T \ ancIn G T C) \ U) (qExpr U T))

/-- **The run is derivable.** If the latents are roots and IDENTIFY succeeds for `C` in `T`
(with `C ⊆ T` and `T` closed under latent parents), then `Q[C]` derives `identN G U n T C`,
an expression over observed variables whose only `prob` term is `Q[T]`. -/
theorem identN_spec (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) :
    ∀ (n : ℕ) (T C : Finset V), C ⊆ T → IsLatClosed G U T → identifyN G U n T C = true →
      (identN G U n T C).OnlyProb (qExpr U T) ∧ (identN G U n T C).vars ⊆ Uᶜ ∧
        Derives G U (qExpr U C) (identN G U n T C) := by
  intro n
  induction n with
  | zero =>
    intro T C _ _ h
    simp [identifyN] at h
  | succ n ih =>
    intro T C hCT hT h
    have hAT : ancIn G T C ⊆ T := ancIn_subset G T C hCT
    have hCA : C ⊆ ancIn G T C := anc_sup G T C
    have hanc : ∀ v ∈ T ∩ ancIn G T C, ∀ p ∈ T, G.edge p v → p ∈ ancIn G T C :=
      fun v hv p hp e => anc_closed G T C hCT p hp ⟨v, (Finset.mem_inter.mp hv).2, e⟩
    have hTA : T ∩ ancIn G T C = ancIn G T C := Finset.inter_eq_right.mpr hAT
    -- the `anc` step `Q[A] = Σ_{(T ∖ A) ∖ U} Q[T]`
    have hR : Derives G U (qExpr U (ancIn G T C))
        (.sum ((T \ ancIn G T C) \ U) (qExpr U T)) := by
      have h := Derives.anc_step hroot hanc
      rwa [hTA] at h
    have hRO : (Expr.sum ((T \ ancIn G T C) \ U) (qExpr U T)).OnlyProb (qExpr U T) := rfl
    have hRv : (Expr.sum ((T \ ancIn G T C) \ U) (qExpr U T)).vars ⊆ Uᶜ :=
      Finset.union_subset (fun v hv => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2)
        (vars_qExpr_subset U T)
    simp only [identifyN] at h
    by_cases h1 : ancIn G T C = C
    · simp only [identN, if_pos h1]
      refine ⟨hRO, hRv, ?_⟩
      have hC : qExpr U C = qExpr U (ancIn G T C) := by rw [h1]
      rw [hC]
      exact hR
    · rw [if_neg h1] at h
      by_cases h2 : ancIn G T C = T
      · rw [if_pos h2] at h
        exact absurd h Bool.false_ne_true
      · rw [if_neg h2] at h
        have hA : IsLatClosed G U (ancIn G T C) := fun v hv u hu e =>
          anc_closed G T C hCT u (hT v (hAT hv) u hu e) ⟨v, hv, e⟩
        have hT'A : ccIn G U (ancIn G T C) C ⊆ ancIn G T C := ccIn_subset G U _ C hCA
        have hCT' : C ⊆ ccIn G U (ancIn G T C) C := cc_sup G U _ C
        have hT' : IsLatClosed G U (ccIn G U (ancIn G T C) C) := fun v hv u hu e =>
          cc_closed G U _ C hCA u (hA v (hT'A hv) u hu e) ⟨v, hv, Or.inr ⟨hu, e⟩⟩
        have hcl : ∀ u ∈ U, ∀ v ∈ ancIn G T C, G.edge u v →
            (u ∈ ccIn G U (ancIn G T C) C ↔ v ∈ ccIn G U (ancIn G T C) C) :=
          fun u hu v hv e =>
            ⟨fun hu' => cc_closed G U _ C hCA v hv ⟨u, hu', Or.inl ⟨hu, e⟩⟩,
              fun hv' => cc_closed G U _ C hCA u (hA v hv u hu e) ⟨v, hv', Or.inr ⟨hu, e⟩⟩⟩
        -- the rest of the run, from `T' = ccIn G U A C`
        obtain ⟨hE, hvE, hdE⟩ := ih _ C hCT' hT' h
        -- the block step `Q[T'] = B`, with `B` in `Q[A]`
        obtain ⟨hB, hvB, hdB⟩ := blockExpr_spec hroot hcl
        rw [Finset.inter_eq_right.mpr hT'A] at hdB
        simp only [identN, if_neg h1]
        refine ⟨Expr.onlyProb_substProb hRO _,
          (Expr.vars_substProb_subset _ _).trans (Finset.union_subset
            ((Expr.vars_substProb_subset _ _).trans (Finset.union_subset hvE hvB)) hRv), ?_⟩
        exact Derives.trans (Derives.trans hdE (Derives.substProb hdB hE))
          (Derives.substProb hR (Expr.onlyProb_substProb hB _))

/-! ## IDENTIFY from `V` -/

/-- **IDENTIFY from `V` as an expression**, following `IdAlgo.identifyTop`: the block step
from `V` to the c-closure of `C`, then the run. -/
def topExpr (G : DAG V) (U C : Finset V) : Expr V :=
  (identN G U (Fintype.card V + 1) (ccIn G U Finset.univ C) C).substProb
    (blockExpr G U Finset.univ (ccIn G U Finset.univ C))

/-- **IDENTIFY from `V` is derivable.** If the latents are roots and
`identifyTop G U C = true`, then `Q[C]` derives `topExpr G U C`, an expression in `Q[V]`
over observed variables. -/
theorem topExpr_spec (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {C : Finset V}
    (h : identifyTop G U C = true) :
    (topExpr G U C).OnlyProb (qExpr U Finset.univ) ∧ (topExpr G U C).vars ⊆ Uᶜ ∧
      Derives G U (qExpr U C) (topExpr G U C) := by
  have hD : C ⊆ ccIn G U Finset.univ C := cc_sup G U _ C
  have hcl : ∀ u ∈ U, ∀ v ∈ (Finset.univ : Finset V), G.edge u v →
      (u ∈ ccIn G U Finset.univ C ↔ v ∈ ccIn G U Finset.univ C) := fun u hu v _ e =>
    ⟨fun hu' => cc_closed G U _ C (Finset.subset_univ C) v (Finset.mem_univ v)
        ⟨u, hu', Or.inl ⟨hu, e⟩⟩,
      fun hv' => cc_closed G U _ C (Finset.subset_univ C) u (Finset.mem_univ u)
        ⟨v, hv', Or.inr ⟨hu, e⟩⟩⟩
  have hlat : IsLatClosed G U (ccIn G U Finset.univ C) := fun v hv u hu e =>
    cc_closed G U _ C (Finset.subset_univ C) u (Finset.mem_univ u) ⟨v, hv, Or.inr ⟨hu, e⟩⟩
  obtain ⟨hE, hvE, hdE⟩ := identN_spec hroot _ _ C hD hlat h
  obtain ⟨hB, hvB, hdB⟩ := blockExpr_spec hroot hcl
  rw [Finset.univ_inter] at hdB
  exact ⟨Expr.onlyProb_substProb hB _,
    (Expr.vars_substProb_subset _ _).trans (Finset.union_subset hvE hvB),
    Derives.trans hdE (Derives.substProb hdB hE)⟩

/-- **IDENTIFY from `V` gives an expression without `do`.** -/
theorem topExpr_doFree (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {C : Finset V}
    (h : identifyTop G U C = true) : (topExpr G U C).DoFree :=
  (topExpr_spec hroot h).1.doFree (doFree_qExpr_univ U).1

end Formula
