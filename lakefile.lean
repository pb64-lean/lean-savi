import Lake
open Lake DSL

/-!
Lake builds Core, Spec, Theory and their tests. Bazel builds every layer,
including Runtime's pg-lean dependency and Store's generated database library.
-/

package «lean-savi» where
  version := v!"0.1.0"
  description := "A runtime for safe anytime-valid inference"
  keywords := #["e-process", "anytime-valid", "sequential-testing", "bazel"]
  homepage := "https://github.com/pb64-lean/lean-savi"
  license := "Apache-2.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.35.0"

@[default_target]
lean_lib Savi.Core where
  srcDir := "lean"

@[default_target]
lean_lib Savi.Spec where
  srcDir := "lean"

@[default_target]
lean_lib Savi.Theory where
  srcDir := "lean"

lean_exe «mathlib_cache_test» where
  srcDir := "lean"
  root := `Test.MathlibCacheTest

lean_exe «core_test» where
  srcDir := "lean"
  root := `Test.CoreTest

lean_exe «spec_test» where
  srcDir := "lean"
  root := `Test.SpecTest

lean_lib «AxiomCheck» where
  srcDir := "lean"
  roots := #[`Test.AxiomCheck, `Test.AxiomCheckFixture]

lean_exe «core_axioms_test» where
  srcDir := "lean"
  root := `Test.CoreAxiomsTest

lean_exe «spec_axioms_test» where
  srcDir := "lean"
  root := `Test.SpecAxiomsTest

lean_exe «theory_axioms_test» where
  srcDir := "lean"
  root := `Test.TheoryAxiomsTest
