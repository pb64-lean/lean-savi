# Contributing to lean-savi

Thank you for helping improve lean-savi. The project is pre-release, so a
change may refine both the implementation and the public API, but
compatibility and migration consequences should be made explicit.

Participation is governed by the [Code of Conduct](CODE_OF_CONDUCT.md).
Security-sensitive reports belong in the private channel described in
[SECURITY.md](SECURITY.md), not a public issue.

## Development setup

The repository builds standalone; no sibling checkout is required. Install
Bazelisk, or Bazel as selected by [`.bazelversion`](.bazelversion), elan with
the toolchain named by [`lean-toolchain`](lean-toolchain), and Nix, which the
persistence layer's build rules use to provision PostgreSQL.

Run the authoritative checks, including the separately rooted consumer
fixture, from the repository root:

```sh
tools/check.sh
```

The script stops on the first failing command and returns its exit status.
When filtering output in other Bash scripts, enable `set -euo pipefail`;
matching a line containing `FAILED` must never turn a failed check into a
successful gate. Required reviews must return successfully before a change
is considered reviewed; an interrupted review leaves its findings unresolved.

The test run includes every layer's assurance target and axiom check, the
live PostgreSQL tests of the store, the loopback test of the service
binding, and the consolidated checks over the facade.

Changes to module metadata, toolchain ownership, public Bazel labels or the
import facade must also pass the separately rooted consumer fixture (excluded
from the parent workspace by `.bazelignore`):

```sh
(cd integration/downstream && bazel test //... --lockfile_mode=error)
```

Lake provides the editor project model. A passing Lake build does not replace
Bazel validation: Bazel defines the release-shaped dependency graph, the
target boundaries and the toolchain used by the project.

The committed module lockfile should not change during an ordinary edit. After
an intentional `MODULE.bazel`, Mathlib pin or toolchain change, refresh it
explicitly and review the resulting diff:

```sh
bazel mod graph --lockfile_mode=update
bazel build //... --lockfile_mode=error
bazel test //... --lockfile_mode=error
(cd integration/downstream && bazel mod graph --lockfile_mode=error)
```

## Change guidelines

- Every public theorem is listed in its package's `lean_assurance_test` with
  its exact type. Add the entry with the theorem.
- No `sorry`, custom axioms, `native_decide` or `set_option maxHeartbeats`.
- Keep the runtime and the store on exact rational arithmetic.
- When a statement of the specification cannot be stated or proved as written,
  keep its name, state the nearest provable form and record the change and its
  reason in `docs/deviations.md`.
- Follow the layering in `AGENTS.md`: Core imports nothing, Spec imports Core,
  Theory is the only layer importing Mathlib, Runtime never imports Theory.
- Keep Bazel dependencies aligned with Lean imports, and keep Lake declarations
  aligned with Bazel targets when files move.
- Update the README theorem inventory and the changelog with behavior, API or
  statement changes.

Prefer small commits that leave both build systems green. A pull request
should explain the contract being changed, any compatibility implications, and
which checks establish the new behavior.

## Licensing

By contributing, you agree that your contributions are licensed under the
[Apache License 2.0](LICENSE).
