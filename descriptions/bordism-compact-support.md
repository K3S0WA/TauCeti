Title: feat: compact supports in unoriented bordism
WAITING on `claude/rel-bordism-group`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

This PR proves that every class of the unoriented bordism group of a space, or of a pair, comes from a compact subset, and that every relation does. Hence the groups commute with directed unions, if every compact subset lies in a member. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.3 Boundary and homology theory (B2.3)": "Prove arbitrary disjoint unions and filtered CW continuity from compact source support."

- `BordismGroup.exists_isCompact_map_eq` and `exists_isCompact_map_inclusion_eq_zero`, and the same for `RelBordismGroup`: classes and relations.
- `BordismGroup.directLimitEquiv` and `RelBordismGroup.directLimitEquiv`, with their values on the members: the group of `X` is the direct limit of those of the members.
- `exists_subset_subcomplex_of_isCompact`: a directed family of subcomplexes with union a Hausdorff CW complex satisfies the condition on compact subsets.
- `AddCommGroup.DirectLimit.lift_bijective`: a homomorphism from a direct limit is bijective if every element of the target comes from a member and every element of a member with image zero vanishes later.
- `RelBordismGroup.map_map`: two induced homomorphisms in turn, for any map that agrees with the composition.

Not here: disjoint unions, which are the next PR; CW approximation of arbitrary spaces.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds, and no bordism groups. For direct limits `AddCommGroup.DirectLimit.lift_injective` needs the maps from the members to be injective, which they are not here.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the cycles and bordisms but no bordism groups. Searched it for `BordismGroup` and `RelBordismGroup`, and the open PRs for bordism with the words of this title: nothing.
- Q3 Hypotheses: checked — the condition on compact subsets: `X = [0, 1]` is the directed union of its finite subsets, whose groups in dimension zero have a limit of infinite rank, while that of `X` is `ℤ/2`. No condition on the topology of `X` is needed.
- Q4 Section variables: checked — no change; unused ones are not in the statements.
- Q5 Proofs of at most 50 lines: checked — all are shorter.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
