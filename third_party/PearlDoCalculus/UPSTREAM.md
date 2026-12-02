# Vendored dependency: PearlDoCalculus

This directory is a **vendored, unmodified copy** of the `PearlDoCalculus` library,
consumed by Causalean as the `pearldocalculus` Lake dependency. It supplies the
**completeness of the ID algorithm** (`Hedge.idCheck_iff`, in
`PearlDoCalculus/Hedge/Complete.lean`): when the latent nodes are roots, the ID check
says yes exactly when `P(Y | do(X))` is identifiable for every choice of value types.
On its own, Causalean proves only the soundness of its checker (`idAlgorithm_sound`);
this library is the base for the converse, the completeness of `idAlgorithm`
(`Causalean/SCM/ID/DiscreteID/Completeness.lean`).

## Upstream

- **Origin:** https://github.com/Johaan70/PearlDoCalculus
- **Tag:** `v4.285`
- **Commit:** `bc7c4819ed1ec56289d4bfd42e19f6c7f9fdfbd7`
  ("Module system: every library file is a Lean module, so Causalean's module files
  can import the library (v4.285)")
- **License:** Apache-2.0 — see `LICENSE` in this directory.

## Why vendored (not a git require)

A path dependency builds from a fresh clone without network access to a second
repository, and keeps the pinned source next to the code that uses it (as for
`third_party/lean-rademacher` and `third_party/optlib`). Unlike those two, this copy
is **not adapted**: upstream already pins `leanprover/lean4:v4.33.0` and Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`, the same as Causalean's `lakefile.toml`,
and since `v4.285` every library file is a Lean `module` (`requiresModuleSystem :=
true`), so Causalean's module files can import it.

## What is vendored

Copied byte-for-byte from the tag:

- `PearlDoCalculus.lean` and `PearlDoCalculus/` — the whole library (125 files);
- `lakefile.lean` — unchanged;
- `LICENSE`.

## What is left out

- `Tool/` — the `idcheck` command-line front end. `lakefile.lean` still declares the
  `idcheck` executable (rooted at `Tool.IdCheck`); Lake builds a dependency's targets
  only on demand, so this is harmless unless someone asks for that executable.
- `verification/` (axiom and public-statement audits and their outputs), `scripts/`
  (the upstream gate), `examples/`, `docs/`, `notes/`, `.github/`, `.claude/`.
- `README.md`, `EXPLAINER.md`, `HANDOFF.md`, `CLAUDE.md` — upstream documentation.
- `lean-toolchain` and `lake-manifest.json` — the toolchain and every shared package
  revision are pinned by Causalean's own `lean-toolchain` and `lake-manifest.json`,
  which agree with upstream's.

## Updating

Re-copy the four items above from a newer upstream tag (excluding `.lake`/`.git`),
check that its Lean and Mathlib pins still match Causalean's, and update the tag and
commit in this file. Do not edit the vendored source here: fix upstream and re-vendor.
