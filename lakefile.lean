import Lake
open Lake DSL

/-!
Lake builds Core, Spec, Theory and their tests. It shares the PostgreSQL and
TLS pins with Bazel, which builds every layer and generates Store's database library.
-/

package «lean-savi» where
  version := v!"0.1.0"
  description := "A runtime for safe anytime-valid inference"
  keywords := #["e-process", "anytime-valid", "sequential-testing", "bazel"]
  homepage := "https://github.com/pb64-lean/lean-savi"
  license := "Apache-2.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.35.0"

require «lean-pgx» from git
  "https://github.com/pb64-lean/lean-pgx.git" @ "763b7142fe4bec3ec52661e4fc8107f0894be1a2"

require «pg-lean» from git
  "https://github.com/pb64-lean/pg-lean.git" @ "06dbb73bb184d9da506976208fe52c8a08280035"

require «tls13-lean» from git
  "https://github.com/pb64-lean/tls13-lean.git" @ "a7077f0071de8abedc724d968f60d0c770a4b227"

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
