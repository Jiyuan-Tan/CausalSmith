module

public import PearlDoCalculus.Identification

/-!
# The Verma constraint in the classical example

Vertices: `0 = u` (latent), `1 = a`, `2 = b`, `3 = c`, `4 = d`.
Edges: `a → b → c → d` and `b ↔ d` (`u → b`, `u → d`).

No conditional independence among the observed variables captures this graph, but

  `Σ_b P(b | a) · P(d | a, b, c)`  does not depend on `a`

(Verma & Pearl 1990). Such a "Verma constraint" is an equality constraint on the
observed distribution that is not a conditional independence. It shows that Tian's
c-factors (`Identification/CFactor`, `Identification/Identify`) say more about the
observed distribution than d-separation does.

**Proof.**

1. `verma_identify`: `P(a,b,c) · P(a) · Q[{u,b,d}] = P(a,b,c,d) · P(a,b)`, from
   `anc_factor` on four ancestral sets. So with positive `P`,
   `Q[{u,b,d}] = P(a,b,c,d) P(a,b) / (P(a,b,c) P(a)) = P(b | a) P(d | a,b,c)`
   (`vermaF_eq_Q`).
2. `verma_Q`: the sum of `Q[{u,b,d}]` over `b` depends only on `c` and `d`
   (`verma_sum`: `{u, d}` is ancestral within `{u, b, d}`, and the parents of `d` are
   `c`, `u`).
3. `verma_constraint`: for every model on the graph with positive `P`, and every choice
   of value types, `Σ_b P(a,b,c,d) P(a,b) / (P(a,b,c) P(a))` is the same for two
   assignments that agree on `c` and `d`, whatever `a` is.

**Main result.** `Verma.verma_constraint`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Identification Identification.CFactor

namespace Verma

/-- The Verma graph: `a → b → c → d`, `u → b`, `u → d`. -/
def vG : DAG (Fin 5) where
  edge u v := (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 0 ∧ (v = 2 ∨ v = 4))
  decEdge := fun u v => inferInstanceAs (Decidable
    ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 0 ∧ (v = 2 ∨ v = 4))))
  rank v := v.val
  rank_strict_mono := by
    intro u v h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

variable {α : Fin 5 → Type*} [∀ v, Nonempty (α v)]

/-- **`Q[{u, b, d}]` expressed through `P`**, without division. -/
theorem verma_identify (M : vG.CausalModel α) (a : Assignment (α := α) ({0} : Finset (Fin 5))ᶜ) :
    M.marginal (({0} : Finset (Fin 5))ᶜ ∩ {0, 1, 2, 3})
          (a.restrict (compl_inter_subset_compl {0} {0, 1, 2, 3})) *
        M.marginal (({0} : Finset (Fin 5))ᶜ ∩ {1}) (a.restrict (compl_inter_subset_compl {0} {1})) *
        Q M {0} {0, 2, 4} a =
      M.marginal (({0} : Finset (Fin 5))ᶜ ∩ Finset.univ)
          (a.restrict (compl_inter_subset_compl {0} Finset.univ)) *
        M.marginal (({0} : Finset (Fin 5))ᶜ ∩ {0, 1, 2})
          (a.restrict (compl_inter_subset_compl {0} {0, 1, 2})) := by
  have hT : ∀ u ∈ ({0} : Finset (Fin 5)), ∀ v, vG.edge u v →
      (u ∈ ({0, 2, 4} : Finset (Fin 5)) ↔ v ∈ ({0, 2, 4} : Finset (Fin 5))) := by decide
  have E1 := anc_factor M {0} {0, 1, 2} {0, 2, 4} (by decide) hT a
  have E2 := anc_factor M {0} {0, 1, 2, 3} {0, 2, 4} (by decide) hT a
  have E3 := anc_factor M {0} {1} {0, 2, 4} (by decide) hT a
  have E4 := anc_factor M {0} Finset.univ {0, 2, 4} (by decide) hT a
  rw [show ({0, 1, 2} ∩ {0, 2, 4} : Finset (Fin 5)) = {0, 2} by decide,
    show ({0, 1, 2} ∩ ({0, 2, 4} : Finset (Fin 5))ᶜ : Finset (Fin 5)) = {1} by decide] at E1
  rw [show ({0, 1, 2, 3} ∩ {0, 2, 4} : Finset (Fin 5)) = {0, 2} by decide,
    show ({0, 1, 2, 3} ∩ ({0, 2, 4} : Finset (Fin 5))ᶜ : Finset (Fin 5)) = {1, 3} by decide] at E2
  rw [show ({1} ∩ {0, 2, 4} : Finset (Fin 5)) = ∅ by decide, Q_empty,
    show ({1} ∩ ({0, 2, 4} : Finset (Fin 5))ᶜ : Finset (Fin 5)) = {1} by decide] at E3
  rw [show (Finset.univ ∩ ({0, 2, 4} : Finset (Fin 5))ᶜ : Finset (Fin 5)) = {1, 3} by decide,
    show (Finset.univ ∩ {0, 2, 4} : Finset (Fin 5)) = {0, 2, 4} by decide] at E4
  rw [E1, E2, E3, E4]
  ring

/-- The observed function `P(a,b,c,d) P(a,b) / (P(a,b,c) P(a))`, that is,
`P(b | a) · P(d | a, b, c)`. -/
noncomputable def vermaF (M : vG.CausalModel α)
    (a : Assignment (α := α) ({0} : Finset (Fin 5))ᶜ) : ENNReal :=
  M.marginal (({0} : Finset (Fin 5))ᶜ ∩ Finset.univ)
        (a.restrict (compl_inter_subset_compl {0} Finset.univ)) *
      M.marginal (({0} : Finset (Fin 5))ᶜ ∩ {0, 1, 2})
        (a.restrict (compl_inter_subset_compl {0} {0, 1, 2})) /
    (M.marginal (({0} : Finset (Fin 5))ᶜ ∩ {0, 1, 2, 3})
        (a.restrict (compl_inter_subset_compl {0} {0, 1, 2, 3})) *
      M.marginal (({0} : Finset (Fin 5))ᶜ ∩ {1}) (a.restrict (compl_inter_subset_compl {0} {1})))

/-- With positive `P` the observed function is exactly the factor `Q[{u, b, d}]`. -/
theorem vermaF_eq_Q (M : vG.CausalModel α)
    (hpos : ∀ b, M.marginal ({0} : Finset (Fin 5))ᶜ b ≠ 0)
    (a : Assignment (α := α) ({0} : Finset (Fin 5))ᶜ) :
    vermaF M a = Q M {0} {0, 2, 4} a := by
  unfold vermaF
  have h1 := marginal_restrict_ne_zero M (compl_inter_subset_compl {0} {0, 1, 2, 3}) a (hpos a)
  have h2 := marginal_restrict_ne_zero M (compl_inter_subset_compl {0} {1}) a (hpos a)
  symm
  rw [ENNReal.eq_div_iff (mul_ne_zero h1 h2)
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  exact verma_identify M a

/-- The sum of `Q[{u, b, d}]` over `b` depends only on `c` and `d`. -/
theorem verma_Q (M : vG.CausalModel α) (a a' : Assignment (α := α) ({0} : Finset (Fin 5))ᶜ)
    (hc : a ⟨3, by decide⟩ = a' ⟨3, by decide⟩) (hd : a ⟨4, by decide⟩ = a' ⟨4, by decide⟩) :
    ∑' x' : Assignment (α := α) (({0, 2, 4} ∩ ({0, 4} : Finset (Fin 5))ᶜ) \ {0}),
        Q M {0} {0, 2, 4} (updX {0} (({0, 2, 4} ∩ ({0, 4} : Finset (Fin 5))ᶜ) \ {0}) a x') =
      ∑' x' : Assignment (α := α) (({0, 2, 4} ∩ ({0, 4} : Finset (Fin 5))ᶜ) \ {0}),
        Q M {0} {0, 2, 4} (updX {0} (({0, 2, 4} ∩ ({0, 4} : Finset (Fin 5))ᶜ) \ {0}) a' x') := by
  have key : ∀ z : Fin 5, z ∉ ({0} : Finset (Fin 5)) →
      (z ∈ ({0, 2, 4} : Finset (Fin 5)) ∩ {0, 4} ∨
        ∃ t ∈ ({0, 2, 4} : Finset (Fin 5)) ∩ {0, 4}, vG.edge z t) → z = 3 ∨ z = 4 := by
    decide
  refine verma_sum M {0} {0, 2, 4} {0, 4}
    (show ∀ v ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ u ∈ ({0} : Finset (Fin 5)), vG.edge u v →
      u ∈ ({0, 2, 4} : Finset (Fin 5)) by decide)
    (by decide) a a' (fun z hz hz' => ?_)
  rcases key z hz hz' with rfl | rfl
  · exact hc
  · exact hd

-- In a module, Lean lifts the `by decide` proofs of a statement into auxiliary lemmas,
-- which `#check` then prints by name. This option keeps them inline, as before the move to
-- the module system, so the printed statement stays the one in
-- `verification/public_statements.txt`.
set_option backward.proofsInPublic true in
/-- **The Verma constraint.** For every model on the Verma graph with positive `P`,
`Σ_b P(a,b,c,d) P(a,b) / (P(a,b,c) P(a))` is the same for two assignments that agree on
`c` and `d`; so it does not depend on `a`. -/
theorem verma_constraint (M : vG.CausalModel α)
    (hpos : ∀ b, M.marginal ({0} : Finset (Fin 5))ᶜ b ≠ 0)
    (a a' : Assignment (α := α) ({0} : Finset (Fin 5))ᶜ)
    (hc : a ⟨3, by decide⟩ = a' ⟨3, by decide⟩) (hd : a ⟨4, by decide⟩ = a' ⟨4, by decide⟩) :
    ∑' x' : Assignment (α := α) (({0, 2, 4} ∩ ({0, 4} : Finset (Fin 5))ᶜ) \ {0}),
        vermaF M (updX {0} (({0, 2, 4} ∩ ({0, 4} : Finset (Fin 5))ᶜ) \ {0}) a x') =
      ∑' x' : Assignment (α := α) (({0, 2, 4} ∩ ({0, 4} : Finset (Fin 5))ᶜ) \ {0}),
        vermaF M (updX {0} (({0, 2, 4} ∩ ({0, 4} : Finset (Fin 5))ᶜ) \ {0}) a' x') := by
  simp only [vermaF_eq_Q M hpos]
  exact verma_Q M a a' hc hd

end Verma
