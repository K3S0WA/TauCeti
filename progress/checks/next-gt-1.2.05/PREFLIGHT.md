# GT1.2.05 preflight — held, not launched

Canonical `GeometricTopology/README.md:335–336` asks for the canonical radial `SmoothCollar` of
the ball exterior. Current upstream main is `0147d8665127319bb41bc35528494e8f81dd9ced`; the
relevant ball-exterior/collar files and Lean/Mathlib pins are unchanged from GT1.2.04.

Fresh exact searches found zero open PRs naming `sphereBicollar`, zero open PRs combining
`SmoothCollar` and `ballExterior`, and zero matching radial-ball-collar Intentions. Raw responses
are in `api/`. This absence does not override the existing reservation.

The live `#285` response, also in `api/`, still carries `administrative-hold` and scopes **“Layer 1
gluing track: smooth collar neighbourhoods and collar-specific prerequisites”**. Constructing
GT1.2.05's `SmoothCollar` is within that scope. Its dated reservation note does not remove the
binding hold. Therefore no GT1.2.05 run or worktree was started. GT1.2.06 remains
dependency-blocked. The next eligible standalone ball-exterior target is GT1.2.07.
