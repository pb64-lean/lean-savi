# lean-savi

[![CI](https://github.com/pb64-lean/lean-savi/actions/workflows/ci.yml/badge.svg)](https://github.com/pb64-lean/lean-savi/actions/workflows/ci.yml)
[![Assurance](https://github.com/pb64-lean/lean-savi/actions/workflows/assurance.yml/badge.svg)](https://github.com/pb64-lean/lean-savi/actions/workflows/assurance.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)

lean-savi is a Lean 4 library and service for safe anytime-valid inference. It
owns the sequential-evidence side of a study while knowing nothing about the
subject of the study: enrollment order, selection, assignment, tickets,
propensities, admission order, clipping, stakes, e-factors, mixtures,
decisions, error budgets, and their persistence. The host owns the outcome
type, the score function, the exclusion rules and the meaning of the null.

The design input is the specification in [`docs/spec.tex`](docs/spec.tex)
(rendered as [`docs/spec.pdf`](docs/spec.pdf)). Every theorem the
specification attaches to an interface or a persistence invariant is proved in
Lean with no `sorry`, no custom axioms and no `native_decide`, and the runtime
computes with exact rationals throughout.

> [!IMPORTANT]
> lean-savi is pre-release software. The `0.1.0` module version is a
> development coordinate, not a compatibility promise, and public APIs may
> change before the first release.

## Layout

| Path | Import | Contents |
| --- | --- | --- |
| `lean/Savi.lean` | `Savi` | The public facade |
| `lean/Savi/Core` | `Savi.Core` | Clipping, betting e-factors, component wealth, evidence, decisions |
| `lean/Savi/Spec` | `Savi.Spec` | The study specification, its validity, selection, allocation |
| `lean/Savi/Theory` | `Savi.Theory` | The nulls, supermartingale and anytime-validity theorems (Mathlib) |
| `lean/Savi/Runtime` | `Savi.Runtime` | The store relations, the operations, the evaluation cache, digests |
| `lean/Savi/Store` | `Savi.Store` | The PostgreSQL store over the migrations and queries in `sql/` |
| `lean/Savi/Service` | `Savi.Service` | The transport-agnostic request and response encoding |
| `lean/Test` | | Cross-package tests and fixtures |
| `integration/downstream` | | A separate Bazel root that consumes the module |

The dependency direction is Core ← Spec ← Theory, Runtime ← Store ← Service.
Bazel is the authoritative build; the Lake project mirrors the layout for
editors.

## Prerequisites

- Bazel or Bazelisk using [`.bazelversion`](.bazelversion);
- elan, with the toolchain named in [`lean-toolchain`](lean-toolchain), which
  is the release Mathlib's pin selects;
- Nix, used by the persistence layer's build rules to provision PostgreSQL for
  generation and live tests.

```sh
elan toolchain install "$(cat lean-toolchain)"
bazel build //...
bazel test //...
```

The Mathlib cache is materialized from the single commit pinned in
[`lake-manifest.json`](lake-manifest.json) without a source fallback, limited
to the module roots the theory imports.

## Status

See [`docs/roadmap.md`](docs/roadmap.md) for the phases and
[`docs/deviations.md`](docs/deviations.md) for every place where a statement
of the specification is kept under its name in a corrected form. The theorem
inventory is consolidated in this file as the phases land.

## License

Apache-2.0. See [LICENSE](LICENSE).
