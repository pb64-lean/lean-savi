# Security policy

## Supported versions

lean-savi is pre-release. Only the current main development line receives
security fixes; no released version currently carries a stable support
commitment.

## Reporting a vulnerability

Please do not open a public issue for a suspected vulnerability. Use GitHub's
private vulnerability reporting flow from this repository's **Security** tab.
If that flow is unavailable, contact the repository maintainers privately
through the `pb64-lean` organization before disclosing details publicly.

Include, when possible:

- the affected revision and build or runtime environment;
- a minimal reproduction or proof of concept;
- the expected and observed trust-boundary behavior;
- potential impact; and
- any known mitigation.

The maintainers do not currently promise a response SLA. They will coordinate
validation, remediation, and disclosure through the private report.

## Relevant security boundary

The theorems attached to the runtime hold for data the runtime wrote itself.
Rows written to the store by another path, values submitted with a digest that
does not belong to the registered study, and tickets that are not uniform and
independent of the outcomes are outside the guarantees; the run-checkable
predicates and the database constraints listed in the README are the shipped
detection for the first two. The service encoding carries no authentication:
a deployment must place the binding behind its own access control.
