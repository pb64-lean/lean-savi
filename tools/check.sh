#!/usr/bin/env bash
set -euo pipefail

# Run the authoritative checks, stopping at the first failure.
repository=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$repository"

bazel build //...
bazel test //...
(
  cd integration/downstream
  bazel test //... --lockfile_mode=error
)
