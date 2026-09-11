import Lake
open Lake DSL

/-!
Lake provides the editor project model and a developer build. Bazel remains
the authoritative release and test build.
-/

package «lean-savi» where
  version := v!"0.1.0"
  description := "A runtime for safe anytime-valid inference"
  keywords := #["e-process", "anytime-valid", "sequential-testing", "bazel"]
  homepage := "https://github.com/pb64-lean/lean-savi"
  license := "Apache-2.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.31.0"

@[default_target]
lean_lib «Savi» where
  srcDir := "lean"
  roots := #[`Savi]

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
  roots := #[`Test.AxiomCheck]

lean_exe «core_axioms_test» where
  srcDir := "lean"
  root := `Test.CoreAxiomsTest

lean_exe «spec_axioms_test» where
  srcDir := "lean"
  root := `Test.SpecAxiomsTest

lean_exe «theory_axioms_test» where
  srcDir := "lean"
  root := `Test.TheoryAxiomsTest

-- `Savi.Runtime.Digest` imports pg-lean's SHA-256 (`Pg.Crypto`), which Bazel
-- resolves through the pinned `pg-lean` module; the Lake project does not
-- carry that dependency, so the nine `Savi.Runtime` modules, the facade
-- `Savi` (the default target, which imports them) and these two executables
-- build under Bazel only. Lake serves the editor for Core, Spec, Theory and
-- their tests.
lean_exe «runtime_test» where
  srcDir := "lean"
  root := `Savi.Runtime.Test.RuntimeTest

lean_exe «runtime_axioms_test» where
  srcDir := "lean"
  root := `Savi.Runtime.Test.AxiomsTest

-- `Savi.Store` imports the generated database library `SaviDb`, which the
-- Bazel rule `lean_pg_library` derives from `sql/migrations` and
-- `sql/queries` against a transient PostgreSQL, and pg-lean's connection;
-- the Lake project carries neither, so the nine `Savi.Store` modules, the
-- shared test scripts and these three executables build under Bazel only.
lean_lib «Scripts» where
  srcDir := "lean"
  roots := #[`Test.Scripts]

lean_exe «store_test» where
  srcDir := "lean"
  root := `Savi.Store.Test.StoreTest

lean_exe «store_axioms_test» where
  srcDir := "lean"
  root := `Savi.Store.Test.AxiomsTest

lean_exe «live_runner» where
  srcDir := "lean"
  root := `Savi.Store.Test.LiveRunner

-- `Savi.Service` imports the store's JSON codec of the specification and,
-- for the binding, the toolchain's `Std.Http`; the store builds under Bazel
-- only, so the three `Savi.Service` modules and these three executables
-- build under Bazel only.
lean_exe «service_test» where
  srcDir := "lean"
  root := `Savi.Service.Test.EncodingTest

lean_exe «service_axioms_test» where
  srcDir := "lean"
  root := `Savi.Service.Test.AxiomsTest

lean_exe «loopback_test» where
  srcDir := "lean"
  root := `Savi.Service.Test.LoopbackTest

lean_exe «facade_axioms_test» where
  srcDir := "lean"
  root := `Test.FacadeAxiomsTest

