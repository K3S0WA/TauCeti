Title: feat: the two topologies on the smash product of based spaces

**WAITING** for the branches `claude/smash-product` and `claude/thom-smash`. The first commit is the one of `claude/smash-product`; the second copies the file `TauCeti/Topology/Constructions/SmashSpace.lean` of `claude/thom-smash` unchanged and is to be dropped once that is on main.

Roadmap: GeneralizedCohomology

This PR compares the smash product `TauCeti.BasedTopologicalSpace.smash`, a quotient of the compactly generated product `k(X × Y)`, with `TauCeti.SmashSpace`, the same quotient of the product `X × Y`. The first is the one for which cohomology theories have external products (`TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.4 External and internal products (G1.4)"), the second is the one that appears for Thom spaces ("4.2 Thom spaces and their comparisons (G4.2)"), so products of Thom classes need the comparison.

In `TauCeti.BasedTopologicalSpace.smash`:

- `toSmashSpace`: the continuous map from the first to the second that is the identity on points; it is a bijection (`bijective_toSmashSpace`), natural in based maps (`toSmashSpace_map`).
- `homeomorphSmashSpace`: it is a homeomorphism if `X × Y` is compactly generated, for example if `X` and `Y` are compactly generated and one of them is locally compact.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. Mathlib has no smash product of spaces.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change. Searched on main and in open PRs: "smash".
- Q3 Hypotheses: checked — compact generation of `X × Y` is kept in `homeomorphSmashSpace`: for `X = Y` an uncountable set with a point `∞` whose neighbourhoods are the cocountable sets that contain it, all other points being isolated, one of them the basepoint, `k(X × X)` is discrete, while the quotient of `X × X` is not.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 10 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
