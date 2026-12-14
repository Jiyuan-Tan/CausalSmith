import Lake
open Lake DSL

package «pearldocalculus» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`pp.proofs.withType, false⟩,
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "db584cd6d46c92f209a44c0f1c829460d327499d"

@[default_target]
lean_lib «PearlDoCalculus» where
  -- The library is the root module `PearlDoCalculus` and everything it imports, so a
  -- new file is built only once `PearlDoCalculus.lean` (or a module it imports) imports it.
  -- Every library file is a `module` (since v4.285), so that module files, such as
  -- Causalean's, can import the library: a module cannot import a non-module file.
  requiresModuleSystem := true

/-- The command-line front end of the ID and IDC checks (`Tool/IdCheck.lean`). It imports
nothing from the library: it writes a Lean file over the built library and runs `lean`.
It is a default target, so `lake build` (and the gate) compiles it too. -/
@[default_target]
lean_exe idcheck where
  root := `Tool.IdCheck
