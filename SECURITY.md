# Reporting a vulnerability

For security or soundness concerns, select **Report a vulnerability** on the
repository's Security tab to open a private advisory with the maintainers.
Keep the details private while the report is under review. Include the
affected revision, the declaration or component, the expected guarantee
and a minimal example that demonstrates the issue. [Submit a private report](https://github.com/pb64-lean/lean-savi/security/advisories/new).

## Trust boundary

The declarations under `lean/Savi` define the mathematical and runtime
contracts. Statistical guarantees depend on their stated hypotheses,
including assumptions about the host's data-generating process. The
PostgreSQL implementation assumes writes preserve the store invariant.
[Modeling assumptions and operational limits](docs/deviations.md).

The example in `apps/experiments` serves plaintext HTTP on loopback.
Remote deployments expose a TLS-terminating reverse proxy that enforces
idle connection timeouts and forwards to the loopback listener. The host
protects the API key and database credentials. [Deployment guide](apps/experiments/README.md#run).
