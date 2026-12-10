import Lake
open Lake DSL

package LambertDigits where
  fixedToolchain := true
  weakLeanArgs := #["-j1", "-DmaxHeartbeats=400000"]
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target] lean_lib LambertDigits where
  globs := #[`LambertDigits, `LambertDigits.PaperAudit]
