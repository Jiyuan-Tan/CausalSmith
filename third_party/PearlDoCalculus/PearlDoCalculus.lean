/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Util.ZMod2
public import PearlDoCalculus.Util.PMF
public import PearlDoCalculus.Util.ENNReal
public import PearlDoCalculus.Util.Finset
public import PearlDoCalculus.Util.Assignment
public import PearlDoCalculus.Util.Marginal
public import PearlDoCalculus.SimpleConfounder
public import PearlDoCalculus.SimpleConfounderObservable
public import PearlDoCalculus.MediatorAdjustment
public import PearlDoCalculus.BackdoorGeneral
public import PearlDoCalculus.FrontDoor
public import PearlDoCalculus.FrontDoorObservable
public import PearlDoCalculus.DAG
public import PearlDoCalculus.Reachability
public import PearlDoCalculus.Walks
public import PearlDoCalculus.Blocking
public import PearlDoCalculus.DSeparation
public import PearlDoCalculus.Soundness
public import PearlDoCalculus.EpistemicScope
public import PearlDoCalculus.Examples.DSeparation
public import PearlDoCalculus.DoCalculus
public import PearlDoCalculus.Examples.Rule2
public import PearlDoCalculus.Rule3
public import PearlDoCalculus.Rule3Flag
public import PearlDoCalculus.Adjustment
public import PearlDoCalculus.Examples.Backdoor
public import PearlDoCalculus.Completeness
public import PearlDoCalculus.Identification.Basic
public import PearlDoCalculus.Identification.Bow
public import PearlDoCalculus.Identification.HedgeChain
public import PearlDoCalculus.Identification.HedgeTemplate
public import PearlDoCalculus.Identification.LatentTree
public import PearlDoCalculus.Identification.RootPathModels
public import PearlDoCalculus.Identification.RootPath
public import PearlDoCalculus.Identification.RootTree
public import PearlDoCalculus.Identification.LatentSplit
public import PearlDoCalculus.Identification.CFactor
public import PearlDoCalculus.Identification.TianIff
public import PearlDoCalculus.Identification.CFactorSets
public import PearlDoCalculus.Identification.Identify
public import PearlDoCalculus.Identification.IdSound
public import PearlDoCalculus.Identification
public import PearlDoCalculus.Verma
public import PearlDoCalculus.IdAlgo
public import PearlDoCalculus.Examples.IdRecursion
public import PearlDoCalculus.Idc
public import PearlDoCalculus.Hedge.Defs
public import PearlDoCalculus.Hedge.FromID
public import PearlDoCalculus.Hedge.Tree
public import PearlDoCalculus.Hedge.ParityModels
public import PearlDoCalculus.Hedge.ObsEq
public import PearlDoCalculus.Hedge.Positivity
public import PearlDoCalculus.Hedge.DoGapM1
public import PearlDoCalculus.Hedge.DoGapM2
public import PearlDoCalculus.Hedge.Roots
public import PearlDoCalculus.Hedge.Tails
public import PearlDoCalculus.Hedge.Product
public import PearlDoCalculus.Hedge.ProductBias
public import PearlDoCalculus.Hedge.Complete
public import PearlDoCalculus.Hedge
public import PearlDoCalculus.DoCalc.Expr
public import PearlDoCalculus.DoCalc.Positivity
public import PearlDoCalculus.DoCalc.Sum
public import PearlDoCalculus.DoCalc.Derives
public import PearlDoCalculus.DoCalc.Rules
public import PearlDoCalculus.DoCalc.Soundness
public import PearlDoCalculus.DoCalc.NonAncestors
public import PearlDoCalculus.DoCalc.OuterFrame
public import PearlDoCalculus.DoCalc.AncStep
public import PearlDoCalculus.DoCalc.MaxVertexGraph
public import PearlDoCalculus.DoCalc.MaxVertex
public import PearlDoCalculus.DoCalc.Factorization
public import PearlDoCalculus.DoCalc.Subst
public import PearlDoCalculus.DoCalc.BlockStep
public import PearlDoCalculus.DoCalc.Components
public import PearlDoCalculus.DoCalc.Identify
public import PearlDoCalculus.DoCalc.Products
public import PearlDoCalculus.DoCalc.Complete
public import PearlDoCalculus.DoCalc.Triangle
public import PearlDoCalculus.Idc.Check
public import PearlDoCalculus.Idc.Maximal
public import PearlDoCalculus.Idc.Sound
public import PearlDoCalculus.Idc.Derivation
public import PearlDoCalculus.Idc.CaseOne
public import PearlDoCalculus.Idc.Brook
public import PearlDoCalculus.Idc.ReadUniform
public import PearlDoCalculus.Idc.SwitchSite
public import PearlDoCalculus.Idc.BitNet
public import PearlDoCalculus.Idc.BackdoorPath
public import PearlDoCalculus.Idc.PathChannel
public import PearlDoCalculus.Idc.LemmaP
public import PearlDoCalculus.Idc.Switch
public import PearlDoCalculus.Idc.CaseTwo
public import PearlDoCalculus.Idc.Complete
public import PearlDoCalculus.Computable.Reach
public import PearlDoCalculus.Computable.DSep
public import PearlDoCalculus.Computable.Idc
public import PearlDoCalculus.Examples.Computable
public import PearlDoCalculus.Graphoid.CondIndep
public import PearlDoCalculus.Graphoid.Axioms
public import PearlDoCalculus.Graphoid.Intersection
public import PearlDoCalculus.Graphoid.DSep
public import PearlDoCalculus.Formula.Block
public import PearlDoCalculus.Formula.Effect
public import PearlDoCalculus.Formula.Conditional
public import PearlDoCalculus.Formula.Print
public import PearlDoCalculus.Examples.Formula

/-!
# PearlDoCalculus: Pearl's causal calculus in Lean 4

The root file. It imports every file of the project, so `import PearlDoCalculus` brings
in the whole library, and `lake build` checks all of it. The project formalises Pearl's
theory of causal identification for finite DAGs with finite value types (`PMF`-based, no
measure theory), from d-separation up to the completeness of the ID algorithm and of the
do-calculus for identification. Every main result depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound` (`verification/AuditV480.lean`, and
`verification/AuditFinal.lean` and `verification/AxiomCheck.lean` for the final state, and
`verification/AuditDoCalc.lean` for the completeness of the do-calculus; the modules
themselves print no axioms).

## Layout, in the order of the imports

* `Util/*`: shared small facts (`ZMod 2`, `PMF`, `ENNReal` sums, `Finset`, assignments,
  marginals).
* Hand-built models on fixed small graphs, before the general theory:
  `SimpleConfounder`, `SimpleConfounderObservable`, `MediatorAdjustment` and
  `BackdoorGeneral` (back-door adjustment), `FrontDoor`, `FrontDoorObservable`
  (front-door adjustment).
* Graphs and d-separation: `DAG`, `Reachability`, `Walks`, `Blocking`, `DSeparation`;
  causal models on any DAG in `CausalModel` (imported through `Soundness`).
* Soundness of d-separation: `Soundness/*`, the layers of the Lauritzen route (with
  `Soundness/BayesBall` and `Soundness/Lauritzen`) and the assembly `Soundness/DSepSound`
  (`DSepSound.dsep_sound`); paths instead of walks in `Soundness/WalkPath`, sets in
  `Soundness/SetSound`. `Soundness/Counterexample` and `Examples/DSeparation` check the
  definitions on small graphs; `EpistemicScope` records what the library assumes rather
  than proves.
* The do-calculus: interventions and rules 1 and 2 in `DoCalculus`, rule 3 in `Rule3`
  (with positivity) and `Rule3Flag` (without), checked in `Examples/Rule2`.
* Adjustment formulas with Pearl's path criteria: `Adjustment`
  (`Adjustment.backdoor_adjustment_criterion`,
  `Adjustment.frontdoor_adjustment_criterion`), checked in `Examples/Backdoor`.
* Completeness of d-separation and of the three rules: `Completeness/*`
  (`Completeness.dsep_iff`, `Completeness.dsepSet_iff`, `Completeness.rule1_iff_set`,
  `Completeness.rule2_iff_set`, `Completeness.rule3_iff_set`).
* Identification with latent variables: `Identification/*` (the definition
  `Identification.Identifiable`, the bow and other hedge families, Tian's c-factors and
  `Identification.CFactor.tian_iff`, IDENTIFY and ID soundness), checked in `Examples/IdRecursion`;
  the Verma constraint in `Verma` (`Verma.verma_constraint`).
* The ID algorithm as a computable check: `IdAlgo` (`IdAlgo.idCheck`,
  `IdAlgo.idCheck_sound`); conditional effects in `Idc` (`Idc.idc_sound`).
* Completeness of the ID algorithm: `Hedge/*` (`Hedge.IsHedge`,
  `Hedge.idCheck_false_hedge`, `Hedge.PM.hedge_not_ident`, `Hedge.PM.hedge_not_ident_Y`,
  and the final theorem `Hedge.idCheck_iff`: with the latent variables as roots, the ID
  check says yes exactly when `P(Y | do(X))` is identifiable).
* Completeness of the do-calculus for identification
  (`docs/design-docalc-completeness.md`): `DoCalc/*`, starting with the expressions
  `DoCalc.Expr` and their value `DoCalc.eval` in a causal model (`DoCalc/Expr`), and the
  positivity of interventional marginals (`DoCalc/Positivity`), the laws of sums
  over sets of variables (`DoCalc/Sum`), the derivations `DoCalc.Derives`
  (`DoCalc/Derives`), the three rules for expressions (`DoCalc/Rules`), the
  soundness of derivations, `DoCalc.derives_sound` (`DoCalc/Soundness`), rule 3
  for non-ancestors as a derived step (`DoCalc/NonAncestors`), the marginalization of
  the effect over an ancestral set (`DoCalc/OuterFrame`), and the c-factors as
  expressions with the `anc` step of IDENTIFY (`DoCalc/AncStep`), and the graph lemmas of
  the block step for a vertex without children (`DoCalc/MaxVertexGraph`), and the two
  splits of Tian's recursion, `Q[T] = P_m · Q[T ∖ m]` and `Q[T ∩ S] = P_m · Q[(T ∖ m) ∩ S]`
  (`DoCalc/MaxVertex`), and c-component factorization as a derivation,
  `Q[T] = Q[T ∩ S] · Q[T ∖ S]` for a closed block `S` (`DoCalc/Factorization`), and
  expressions over one term with the substitution lemma (`DoCalc/Subst`), and the `block`
  step of IDENTIFY as a derivation (`DoCalc/BlockStep`), and the c-components of the ID
  check with the factorization of `Q[D]` into them (`DoCalc/Components`), and a run of
  IDENTIFY as one derivation (`DoCalc/Identify`), and derivations of products over a list
  (`DoCalc/Products`), and the completeness of the do-calculus for identification,
  `DoCalc.docalc_complete` (`DoCalc/Complete`), and the triangle: the ID check says yes,
  the effect is identifiable, and the effect is derivable are equivalent,
  `DoCalc.docalc_triangle` (`DoCalc/Triangle`).
* Identification of conditional effects, the IDC algorithm (`docs/design-idc.md`):
  `Idc/*`, starting with the IDC check `Idc.idcCheck` and its single moves `Idc.Movable`
  (`Idc/Check`), and the moved set as the largest set that single moves reach, in any
  order (`Idc/Maximal`, `Idc.Reachable.subset_movedSet`, `Idc.reachable_movedSet`), and
  the soundness of the check, `Idc.idcCheck_sound` (`Idc/Sound`), and a derivation in the
  do-calculus when the check says yes, `Idc.idcCheck_derives`, and conditional
  identifiability from such a derivation, `Idc.identifiableCond_of_derives`
  (`Idc/Derivation`); for the completeness of IDC, case 1, where the condition is
  identifiable, `Idc.idc_only_if_case1` (`Idc/CaseOne`), and Brook's lemma for case 2,
  `Idc.eq_of_cross` (`Idc/Brook`), and Lemma U, `Hedge.PM.read_law_eq`
  (`Idc/ReadUniform`), and the switch site `Hedge.PM.switch_site` (`Idc/SwitchSite`); the
  general tools for the path channel, independent bits and bit networks (`Idc/BitNet`);
  the back-door path of a node that cannot be moved, `Idc.exists_bpath`
  (`Idc/BackdoorPath`); the path channel (`Idc/PathChannel`) and Lemma P, `Idc.lemmaP`
  (`Idc/LemmaP`); the switch at one node, `Idc.Msw` (`Idc/Switch`); the completeness of
  IDC, case 2, `Idc.idc_only_if_case2` (`Idc/CaseTwo`); completeness,
  `Idc.idc_only_if`, and the triangle `Idc.idc_triangle` (`Idc/Complete`).
* The checks, computed (`docs/design-computable.md`): `Computable/*`, with a reachability
  search (`Computable/Reach`) and d-separation decided by the Bayes-ball search, with its
  converse (`Computable.dsepSetB_iff`, `Computable/DSep`), and the IDC check computed,
  `Computable.idcCheckC`, equal to `Idc.idcCheck` (`Computable.idcCheckC_eq`,
  `Computable/Idc`), checked by `decide` on the bow, the front-door graph and Example C of
  `notes/tails-gap.md` in `Examples/Computable`.
* Conditional independence as a graphoid (`docs/design-graphoid.md`): `Graphoid/*`, with
  `Graphoid.CondIndep` for an arbitrary joint law and the causal-model version as its
  special case (`Graphoid.condIndep_fullJoint`, `Graphoid/CondIndep`); the semi-graphoid
  axioms (`Graphoid/Axioms`), and intersection under positivity, with a counterexample
  without it (`Graphoid.condIndep_intersection`,
  `Graphoid.intersection_fails_without_positivity`, `Graphoid/Intersection`); the same
  axioms for d-separation of sets, with intersection and composition (`Graphoid.dsep_symm`,
  `Graphoid.dsep_weakUnion`, `Graphoid.dsep_contraction`, `Graphoid.dsep_intersection`,
  `Graphoid/DSep`).
* The identifying formula (`docs/design-formula.md`): `Formula/*`. The steps of IDENTIFY
  as computed expressions, with their derivations (`Formula.blockN_spec`,
  `Formula.identN_spec`, `Formula.topExpr_spec`, `Formula/Block`), and the formula for
  `P(Y | do(X))`, derivable when the ID check says yes (`Formula.idFormula`,
  `Formula.idFormula_derives`, `Formula/Effect`), and the formula for `P(Y | do(X), W)`,
  derivable when the IDC check says yes (`Formula.idcFormula`,
  `Formula.idcFormula_derives`, `Formula/Conditional`); a printer to text with the
  variable names, display only and not verified (`Formula.render`, `Formula/Print`); on
  the front-door and back-door graphs the computed expression evaluates to the textbook
  formula in every positive model (`Examples.FormulaExamples.fd_formula_eval`,
  `Examples.FormulaExamples.bd_formula_eval`, `Examples/Formula`).

`HANDOFF.md` describes the mathematics and the history and has the file map;
`docs/results.md` explains the results in detail.
-/

@[expose] public section
