# Experiments HTTP API

A separate application package wrapping the SAVI library in a small,
Statsig-comparable experiments API. The server is a Lean executable:
`//apps/experiments:server`. Lean's `Std.Http.Server` owns HTTP framing and
connections. PostgreSQL persists experiment definitions and SAVI state.

The supported primitive is one immutable, two-arm experiment with one
prespecified scalar outcome. It uses `Design.assigned`, fixed 50/50
allocation, every enrolled unit, and the constant stake grid
`[1, 1/2, 1/4, 1/8]`. The application has no dependency on the Theory layer;
its evidence and decisions come from the library's runtime operations.

## Run

Provision a PostgreSQL database and set the connection URI and an API key in
the environment. The same key authenticates experiment administration,
assignment, outcomes, and results. Keep it on trusted servers.

```sh
export SAVI_DATABASE_URL='postgresql://localhost/experiments'
export SAVI_API_KEY='<choose-a-secret>'
bazel run //apps/experiments:server -- --migrate --host 127.0.0.1 --port 8080
```

Use `--migrate` only when installing the SAVI schema in a new database. On
subsequent starts, omit it. The executable carries the ordered migrations
as Bazel runfiles. Repeated `--migration PATH` arguments can supply them
explicitly. Migration mode installs the separate `savi_experiments`
catalog in the same transaction. Plain startup only attaches an existing
database.

Bind `--host 0.0.0.0` for access through other network interfaces, or leave
the loopback default. Terminate the server with the process supervisor or
Ctrl-C; the PostgreSQL data survives a restart. HTTP is plaintext; a TLS
terminator or private network supplies transport protection.

## Supported endpoints

All endpoints except `GET /healthz` require the `statsig-api-key` header.
POST bodies require `Content-Type: application/json`. Unsupported fields
and statistical options are rejected rather than silently ignored.
Bodies are limited to one MiB and 128 nested containers. Before JSON
parsing, numeric tokens are limited to 128 mantissa digits and exponents
between −64 and 64; rational strings are also checked before conversion.

| Endpoint | Behavior |
| --- | --- |
| `POST /console/v1/experiments` | Register an immutable experiment and return its UUID. |
| `POST /v1/get_config` | Return the unit's persistent arm and that arm's JSON parameters; enroll on the first request. |
| `POST /v1/log_event` | Atomically store a batch of finalized outcomes for one experiment and advance its evidence. |
| `GET /console/v1/experiments/{id}/pulse_metric_result` | Read the experiment's current SAVI result. |
| `GET /healthz` | Listener health endpoint. |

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
must already lie within the registered bound. JSON numbers are decoded as
exact decimal rationals; strings additionally accept integer fractions
such as `"3/4"`. Output rationals use canonical strings. There is no
floating-point calculation.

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

The app reuses the pure SAVI transitions and PostgreSQL transaction
ownership. The app's HTTP adapter, catalog SQL, and admission scheduler are
tested application code, not additional formal theorems. The catalog's
fixed SQL uses bound parameters under the same connection ownership as
SAVI. Keep database writes within the application; arbitrary changes can
invalidate the runtime invariant. The library's other limits remain in
[`docs/deviations.md`](../../docs/deviations.md).

Each operation loads the study's history, and the current runtime performs
list scans and prefix sorting. This implementation is not a claim of
constant-cost ingestion or high-volume serving. A shared managed database
connection serializes requests within one server; database row locks also
serialize writers from separate connections.

## Validation

The tests in `//lean/Test/Experiments` exercise parsing and real HTTP calls
against a fresh PostgreSQL database, including retry conflicts, atomic
batches, out-of-order outcomes, concurrency, and restart persistence.
`tools/check.sh` includes this package in the authoritative repository
build and tests.
