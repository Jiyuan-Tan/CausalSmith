module

public import Causalean.SCM.ID.DiscreteID.Completeness.CheckerAgreement
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlClosure
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlComponent
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlGraph
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlLift
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlRecursion
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlSplit
public import PearlDoCalculus.Hedge.Complete

/-! # Completeness of the ID algorithm

Causalean proves only the soundness of its executable ID checker: `idAlgorithm_sound`
(in `Causalean.SCM.ID.DiscreteID.Checker`) says that a `true` answer identifies the
interventional query, and a `false` answer carries no nonidentifiability claim. The
converse, completeness, is proved in the vendored PearlDoCalculus library
(`third_party/PearlDoCalculus`, tag `v4.285`) for its own ID check: `Hedge.idCheck_iff`
says that, when the latent nodes are roots, the check says yes exactly when
`P(Y | do(X))` is identifiable for every choice of value types.

This directory transfers that converse to `idAlgorithm`. The first step translates a
standard SWIG graph into a PearlDoCalculus graph with root latents
(`Completeness/PearlGraph.lean`); the later steps show that, with enough fuel,
`idAlgorithm` and `IdAlgo.idCheck` on the translated graph give the same answer.
-/
