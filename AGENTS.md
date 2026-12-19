# Repository guidance

lean-savi is a Lean 4 library built and tested with Bazel. Keep changes
suitable for a public Apache-2.0 project: no machine-specific paths, private
service references, credentials, or undocumented dependencies. The library
in `lean/Savi` is domain-agnostic. Domain-specific example applications
belong in `apps/`. Lean declarations define the library's mathematical and
runtime contracts. `docs/deviations.md` records their qualifications and limits.

## Layout and dependency direction

- `lean/Savi.lean` is the public facade; it imports every layer.
- `lean/Savi/Core` holds the core mathematics on exact rationals and the value
  types they need. It imports nothing outside the toolchain.
- `lean/Savi/Spec` holds the study specification and the host boundary. It
  imports Core.
- `lean/Savi/Theory` imports Spec and Mathlib for measure-theoretic results.
  The soundness bridges import Mathlib through Theory. Core, Spec, Runtime,
  Protocol, Store and ProtocolStore stay Mathlib-free.
- `lean/Savi/Runtime` holds the store relations, the operations, the cache,
  canonical serialization and digests. It imports Spec, never Theory.
- `lean/Savi/Protocol` certifies enrollment, settlement and rejection receipts.
  It imports Runtime, never Theory, Mathlib or Store.
- `lean/Savi/Store` holds the PostgreSQL store over `sql/migrations` and
  `sql/queries`. It imports Runtime, never Protocol.
- `lean/Savi/ProtocolStore` holds the protocol journal in PostgreSQL: one
  protocol move as one transaction over the store. It imports Protocol and
  Store, never Theory or Mathlib.
- `lean/Savi/Soundness.lean` imports Runtime and Theory for trace bounds.
- `lean/Savi/ProtocolSoundness.lean` imports Protocol and Soundness for
  certified inference, never Store, ProtocolStore or SaviDb.
- `lean/Savi/StoreSoundness.lean` imports ProtocolSoundness, Soundness,
  Store and ProtocolStore for the PostgreSQL bounds.
- `sql/migrations` and `sql/queries` hold the persistence schema and the
  checked queries the store generates its database library from.
- `lean/Test/` holds cross-package tests and fixtures, including the
  relational emulators of the checked queries. Code used only by tests
  belongs there, never in a production target.
- `apps/experiments` is an example HTTP application built on Runtime and Store.
- `lean/Test/Experiments` holds the application's unit and live integration tests.
- Each Lean source directory owns its `BUILD.bazel`. Parent packages depend on
  child targets instead of compiling a child's sources directly.

## Proof discipline

- No `sorry`, `admit`, custom axioms or `native_decide`. Every public theorem
  is named in the `lean_assurance_test` of its package, and its axioms are
  among `propext`, `Classical.choice` and `Quot.sound` and no other. A theorem
  missing from its check is a defect. Prop-valued structure fields, which the
  toolchain registers as theorems, are listed too. Every public theorem is
  also enumerated in the axiom check test of its layer
  (`lean/Test/AxiomCheck.lean`), which fails on an unlisted public theorem;
  the `lean_assurance_test` does not detect one, so keep both lists complete
  by hand whenever a theorem or a Prop-valued field is added. Theorem-kind
  constants the toolchain
  generates under reserved names (`injEq`, `sizeOf_spec`, `ofNat_ctorIdx`,
  `congr_simp`, equation lemmas, `_proof_N`, `_simp_N` and the like) are not
  public theorems and stay outside the list; the exact-mode scan of every
  constant of the package still covers them for `sorry` and disallowed
  axioms.
- Arithmetic helpers live in a namespace that cannot collide with a
  toolchain namespace (`Savi.Rational`, never `Savi.Rat`), so that a
  toolchain lemma named inside `namespace Savi` resolves to the toolchain.
- No `set_option maxHeartbeats`; split declarations instead.
- The runtime and the store compute with `ℚ` and `ℕ`, never `Float`.
- A docstring states exactly what a theorem proves. Hypotheses that stored data
  cannot check are named modeling assumptions; hypotheses that stored data can
  check ship as a `Bool`-valued predicate over the store with the SQL query
  that evaluates it.
- A public statement that is false or unprovable as written is kept under
  its name in the corrected form, or as a named counterexample, and recorded
  in `docs/deviations.md`. Never drop a name silently.
- Comments are timeless. Use the library's vocabulary.
- No configuration option without a second scenario that needs it.

## Builds and dependency metadata

Bazel is the authoritative build and test system. The language server is
the root target `//:lean_lsp` (`bazel run //:lean_lsp`), whose `deps` must
name every library a buffer may import. The root `lakefile.lean` supports
editors and developer builds for Core, Spec, Theory and their tests.
Release correctness stays independent of Lake-only behavior.

Run these checks before handing off a change:

```bash
bazel build //...
bazel test //...
(cd integration/downstream && bazel test //... --lockfile_mode=error)
```

`tools/check.sh` runs all three checks and stops on the first failure. When
filtering command output in a shell, use `set -euo pipefail` and retain the
build or test command's exit status. A matching output line is not evidence
that the command passed. A review is complete only when every required
reviewer returns successfully; retain unresolved findings across failed or
interrupted review rounds.

`bazel test //...` covers, for each layer, its unit tests, its
`lean_assurance_test` and its axiom check, the live PostgreSQL tests of the
store and of the protocol store, and the consolidated checks
`//lean:savi_assurance` and `//lean/Test:facade_axioms_test` over the facade.
A new public theorem is added to its layer's assurance list, its layer's
axiom check and the facade check.

The downstream fixture is a separate Bazel root excluded from the parent
workspace. Run it for changes to module metadata, toolchain ownership, public
Bazel labels or the `Savi` facade.

When `MODULE.bazel`, a module dependency, the Mathlib pin or the toolchain pin
changes, run these commands in the root and downstream workspaces to refresh
and verify both lockfiles.

```bash
bazel mod graph --lockfile_mode=update
bazel mod graph --lockfile_mode=error
```

The Mathlib pin determines the Lean release. `lean-toolchain` must equal
Mathlib's file byte for byte. Both Bazel roots register `lean4_upstream_std_http`
from `@rules_lean//nix:toolchain.nix`. Select a `rules_lean` revision that
provides the matching release. Review both `MODULE.bazel.lock` files with
the source change and commit them when they change. Keep Bazel output
trees, `.lake/`, editor state and generated artifacts out of commits.

## Change discipline

- Inspect the existing worktree and preserve unrelated changes.
- Update tests, the full inventory in `docs/theorems.md`, the principal
  theorem table in `README.md` and `docs/deviations.md` with behavior,
  API or statement changes.
- Keep production packages independent of test targets and fixtures.
- Make cohesive checkpoint commits after the checks pass. Do not fold
  unrelated work into one commit, do not rewrite commits that are not yours,
  and do not push or add a remote from an automated session.
