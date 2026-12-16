# Experiments HTTP API

A separate application package wrapping the SAVI library in a small,
Statsig-comparable experiments API. The server is a Lean executable:
`//apps/experiments:server`. Lean's `Std.Http.Server` owns HTTP framing and
connections. Build the server with the `lean4_upstream_std_http` toolchain
pinned in [MODULE.bazel](../../MODULE.bazel). Its framing patch reports
failed uploads to body readers. PostgreSQL persists experiment definitions
and SAVI state.

The supported primitive is one immutable, two-arm experiment with one
prespecified scalar outcome. It uses `Design.assigned`, fixed 50/50
allocation, every enrolled unit, and the constant stake grid
`[1, 1/2, 1/4, 1/8]`. The application has no dependency on the Theory layer;
its evidence and decisions come from the library's runtime operations.

## Run

Provision a PostgreSQL database and set the connection URI and an API key in
the environment. Include the PostgreSQL username in the URI. This example
uses `experiments` for both the username and the database name. The same
API key authenticates experiment administration, assignment, outcomes, and
results. Keep it on trusted servers.

```sh
export SAVI_DATABASE_URL='postgresql://experiments@localhost/experiments'
export SAVI_API_KEY='<choose-a-secret>'
bazel run //apps/experiments:server -- --migrate --host 127.0.0.1 --port 8080
```

Use `--migrate` only when installing the SAVI schema in a new database. On
subsequent starts, omit it. The executable carries the ordered migrations
as Bazel runfiles. Repeated `--migration PATH` arguments can supply them
explicitly. Migration mode installs the separate `savi_experiments`
catalog in the same transaction. Plain startup only attaches an existing
database.

The `--host` option accepts any IPv4 address. Keep the plaintext listener
on loopback (the default is `127.0.0.1`). For external access, expose only
a TLS-terminating reverse proxy that enforces idle connection timeouts and
forwards to the loopback listener. The application allows up to 256
connections and sets a five-second idle timeout while waiting for the
first byte of a request.

## Supported endpoints

All endpoints except `GET /healthz` require exactly one `statsig-api-key`
header. The constant-time key check compares UTF-8 lengths and accumulates
byte differences across the longer key without stopping at the first
mismatch. POST bodies require `Content-Type: application/json`. The API
rejects unsupported fields and statistical options.
The engine receives a request only after the body ends cleanly. A valid
JSON value followed by a framing error cannot enroll a unit or write an
outcome. Bodies are limited to one MiB and 128 nested containers. Before JSON
parsing, numeric tokens are limited to 128 mantissa digits and exponents
between −64 and 64. Rational strings are limited to 256 characters.

Application errors use one JSON envelope for request validation,
authentication and backend failures. For example, a missing or incorrect
key returns HTTP 401 with the challenge
`WWW-Authenticate: ApiKey realm="experiments", header="statsig-api-key"`
and the body `{"error":{"code":"invalid_api_key","message":"invalid API key"}}`.
HTTP 405 responses contain `Allow: GET` or `Allow: POST` for the requested
endpoint.
The underlying HTTP parser can send a bare status before application
dispatch, including HTTP 413 for an oversized declared `Content-Length`.

| Endpoint | Behavior |
| --- | --- |
| `POST /console/v1/experiments` | Register an immutable experiment and return its UUID. |
| `POST /v1/get_config` | Return the unit's persistent arm and that arm's JSON parameters; enroll on the first request. |
| `POST /v1/log_event` | Atomically store a batch of finalized outcomes for one experiment and advance its evidence. |
| `GET /console/v1/experiments/{id}/pulse_metric_result` | Read the experiment's current SAVI result. |
| `GET /healthz` | Report listener liveness without accessing PostgreSQL. |

This is a subset with explicit SAVI extensions, not a drop-in implementation
of Statsig's statistical methods or SDK protocol. There are no general
targeting rules, telemetry aggregation, arbitrary analysis dimensions,
CUPED adjustments, p-values, confidence intervals, or Bayesian estimates.
Variant parameters are caller-supplied JSON objects.

### Register

```sh
curl -sS http://127.0.0.1:8080/console/v1/experiments \
  -H "statsig-api-key: $SAVI_API_KEY" \
  -H 'Content-Type: application/json' \
  -d '{"name":"sample_test","metricName":"outcome",
       "baseline":{"variant":"baseline"},
       "candidate":{"variant":"candidate"},
       "bound":"1","margin":"0","alpha":"1/20",
       "minAdmitted":20,"maxAdmitted":1000}'
```

Save the returned `data.id` as `EXPERIMENT_ID`. Names contain 2–100 ASCII
letters, digits, underscores, hyphens, or periods. The optional defaults are
bound `1`, margin `0`, alpha `1/20`, minimum `1`, and maximum `1000`.
SAVI validates the specification. Repeating an identical registration
returns the existing experiment with status 200; a new registration uses
201. Reusing a name with a different definition is a conflict; registered
definitions cannot be edited.
Numeric variant parameters compare by exact value, so `1`, `1.0`, and
`1e0` have the same registration identity, including after persistence.
Numeric zeros such as `0e-20` are stored and returned as `0` at any
accepted nesting depth.

### Assign

```sh
curl -sS http://127.0.0.1:8080/v1/get_config \
  -H "statsig-api-key: $SAVI_API_KEY" \
  -H 'Content-Type: application/json' \
  -d '{"configName":"sample_test","user":{"userID":"unit-001"}}'
```

The response carries `name`, `value`, `group_name`, `rule_id`, and a `savi`
extension containing the experiment UUID and propensity. The adapter
atomically returns an existing enrollment or creates one. Repeated calls
preserve the arm, including after restart. An enrollment records the first
assignment; this application does not maintain repeated exposure events.
New enrollment stops at the registered maximum or a terminal decision;
existing assignments remain readable.

### Submit finalized outcomes

```sh
curl -sS http://127.0.0.1:8080/v1/log_event \
  -H "statsig-api-key: $SAVI_API_KEY" \
  -H 'Content-Type: application/json' \
  -d '{"events":[{"eventName":"outcome",
       "user":{"userID":"unit-001"},"value":"1",
       "metadata":{"configName":"sample_test","finalized":true}}]}'
```

Every event must name an enrolled unit and the registered metric. A batch
contains 1–100 events for one experiment and commits atomically. Values
must already lie within the registered bound. JSON numbers and decimal
strings are decoded as exact rationals. Strings also accept integer
fractions such as `"3/4"`. For outcomes and the registration fields
`bound`, `margin`, and `alpha`, the reduced denominator must be at most
10^18 and the absolute reduced numerator must have at most 64 digits.
For example, `1e-18` is accepted and `1e-30` is rejected. Successive
admissions multiply exact rational wealth factors. These limits curb the
growth of the integer numerators and denominators stored in PostgreSQL
`NUMERIC`, which supports up to 131,072 digits before the decimal point.
Longer studies can still reach that ceiling. Output rationals use canonical
strings and may exceed the input precision limits.

Idempotency is by experiment and unit. Repeating the same exact rational
outcome succeeds without a second contribution; a different value is a
conflict. Outcomes are immutable. Event IDs and raw telemetry streams are
outside this contract.

The host must aggregate events over its prespecified observation window
and finalize one outcome per randomized unit, including zero for a
non-conversion. `finalized: true` is a host assertion. The server stores
outcomes received out of order, but admits only the contiguous completed
enrollment prefix. An earlier missing outcome blocks later admissions.
It evaluates after each admission, preserving the first terminal
decision. Outstanding enrolled units can still submit their outcomes.

### Read results

```sh
curl -sS \
  "http://127.0.0.1:8080/console/v1/experiments/$EXPERIMENT_ID/pulse_metric_result?control=baseline&test=candidate&metricID=outcome" \
  -H "statsig-api-key: $SAVI_API_KEY"
```

Use the hyphenated UUID from registration. Uppercase and lowercase hex
digits are accepted. Malformed and unknown UUIDs return HTTP 404.
This GET is read-only. `methodology` identifies SAVI; the result exposes
enrollment/admission counts, component wealth, exact evidence, alpha,
rejection threshold, decision, and provenance digests. It does not label
the evidence as a Statsig likelihood ratio or manufacture a p-value.
`exhausted` means the maximum was reached without rejection, not that the
null was accepted. A terminal decision remains fixed even when additional
outcomes update the evidence. `terminalEvaluation` records the deciding
evaluation's ID, prefix length, evidence, and decision; it is `null` before
the first terminal evaluation. This distinguishes the stopping evidence
from the current evidence.

## Statistical and operational boundary

The host still must establish the assigned-design theorem's null,
measurability, outcome attribution, and conditional-exogeneity assumptions.
Preserving enrollment order prevents network arrival order from choosing
the evidence sequence; it does not by itself establish those assumptions
or make selective missing outcomes valid.

For a fixed roster, `Experiments.outcome_order_independent` proves that
reordering, splitting, or repeating consistent finalized outcomes yields the
same positioned admissions, wealth components, exact evidence, decision and
first stopping prefix. For example, if the second enrollee reports first,
reporting the first enrollee later releases both in enrollment order. Both
prefixes are evaluated even when the two outcomes arrive in one request.
The theorem compares successful calls from a common invariant, drained store.
Evaluation UUIDs and per-request duplicate counts may differ.
[Theorem](OrderIndependence.lean)

The server uses the proved recording and admission operations inside its
PostgreSQL transaction. Live tests cover the HTTP and database behavior.
The catalog's fixed SQL uses bound parameters under the same connection ownership as
SAVI. Keep database writes within the application; arbitrary changes can
invalidate the runtime invariant. The library's other limits remain in
[`docs/deviations.md`](../../docs/deviations.md).

Each operation loads the study's history, and the current runtime performs
list scans and prefix sorting. This implementation is not a claim of
constant-cost ingestion or high-volume serving. Each server serializes
database operations on one managed PostgreSQL connection. Database row
locks also serialize writers from separate connections. The server has no
connection pool or automatic reconnect. If the connection is lost, restore
database availability and restart the server to reconnect. `/healthz`
reports listener liveness and can still return 200 during a database outage.

## Validation

The tests in `//lean/Test/Experiments` exercise CLI and request parsing,
migration commit and rollback on a fresh PostgreSQL database, and real HTTP
calls covering authentication and method headers, truncated and malformed
uploads, oversized chunks, retry conflicts, atomic batches, out-of-order
outcomes, concurrency, and restart persistence. `//apps/experiments:assurance`
also runs the exact audit over the compiled `Main.lean` entry point during
the build. The axiom inventory checks every module, including
`Main.lean`, without starting the server.
`tools/check.sh` includes this package in the authoritative repository
build and tests.
