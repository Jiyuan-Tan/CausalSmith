/-
Copyright (c) 2026 Johan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan, Claude
-/

module

public import Causalean.SCM.ID.DiscreteID.Completeness.CheckerAgreement
public import Causalean.SCM.ID.DiscreteID.Completeness.DoLatentSum
public import Causalean.SCM.ID.DiscreteID.Completeness.LatentSum
public import Causalean.SCM.ID.DiscreteID.Completeness.NotIdentifiable
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlClosure
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlComponent
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlGraph
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlLift
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlMass
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlRecursion
public import Causalean.SCM.ID.DiscreteID.Completeness.PearlSplit
public import Causalean.SCM.ID.DiscreteID.Completeness.RespDo
public import Causalean.SCM.ID.DiscreteID.Completeness.RespModel
public import Causalean.SCM.ID.DiscreteID.Completeness.RespObs
public import PearlDoCalculus.Hedge.Complete

/-! # Completeness of the ID algorithm

Outside this directory, Causalean proves only the soundness of its executable ID checker:
`idAlgorithm_sound` (in `Causalean.SCM.ID.DiscreteID.Checker`) says that a `true` answer
identifies the interventional query, and a `false` answer carries no nonidentifiability
claim. The converse, completeness, is proved in the vendored PearlDoCalculus library
(`third_party/PearlDoCalculus`, tag `v4.285`) for its own ID check: `Hedge.idCheck_iff`
says that, when the latent nodes are roots, the check says yes exactly when
`P(Y | do(X))` is identifiable for every choice of value types.

This directory transfers that converse to `idAlgorithm`. A standard SWIG graph is
translated into a PearlDoCalculus graph whose latents (the variables whose random copy is
not observed) are roots (`Completeness/PearlGraph.lean`). On that translation, with a valid
intervention, an observed outcome disjoint from it and fuel at least the number of base
variables plus one, `idAlgorithm` returns exactly what `IdAlgo.idCheck` returns
(`idAlgorithm_eq_idCheck`, in `Completeness/CheckerAgreement.lean`). With
`Hedge.idCheck_iff`, `idAlgorithm` therefore says yes exactly when the effect is
identifiable in PearlDoCalculus's sense for every choice of nonempty value types
(`idAlgorithm_eq_true_iff_identifiable`).

The supporting files compare the two checks step by step: closures and fuel on the
PearlDoCalculus side (`PearlClosure`), observed sets lifted with their latent parents and
the ancestor step (`PearlLift`), c-components (`PearlComponent`), the IDENTIFY recursion
(`PearlRecursion`) and the split graph against the cut graph (`PearlSplit`).

Toward the same converse for Causalean's own `IdentifiableUnder`, `LatentSum` writes the
observational point mass of a finite structural causal model as a sum over latent values,
and `DoLatentSum` does the same for the post-intervention outcome law (the truncated
factorisation, with the intervened variables pinned to their values). `PearlMass` gives the
matching finite sums on PearlDoCalculus's side. `RespModel` turns a PearlDoCalculus model on the
translated graph into a Causalean model on the same graph (`respSCM`), when every observed node
has a latent parent: the noise of each observed node moves into response functions carried by a
chosen latent parent. `RespObs` shows that the response model has the same observed law, so
positivity and observational equivalence carry over; `RespDo` shows that it has the same
interventional laws. `NotIdentifiable` puts these together: when every observed node has a
latent parent, `idAlgorithm` returns true exactly when the query is `IdentifiableUnder` the
standard positive models for every finite family of value spaces with an inhabited class.
-/
