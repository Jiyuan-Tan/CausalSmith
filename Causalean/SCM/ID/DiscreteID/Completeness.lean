module

public import PearlDoCalculus.Hedge.Complete

/-! # Completeness of the ID algorithm (smoke test of the PearlDoCalculus import)

Causalean proves only the soundness of its executable ID checker: `idAlgorithm_sound`
(in `Causalean.SCM.ID.DiscreteID.Checker`) says that a `true` answer identifies the
interventional query, and a `false` answer carries no nonidentifiability claim. The
converse, completeness, is proved in the vendored PearlDoCalculus library
(`third_party/PearlDoCalculus`, tag `v4.285`) for its own ID check: `Hedge.idCheck_iff`
says that, when the latent nodes are roots, the check says yes exactly when
`P(Y | do(X))` is identifiable for every choice of value types.

This file will hold the bridge that transfers that converse to `idAlgorithm`. For now it
contains no declarations: it only checks that a Causalean module can import the
PearlDoCalculus library across the module system and see `Hedge.idCheck_iff`.
-/

public section

#check Hedge.idCheck_iff
