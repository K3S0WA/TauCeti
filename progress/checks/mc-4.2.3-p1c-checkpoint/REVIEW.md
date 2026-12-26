# P1c checkpoint review — filtered presentation not yet proved

Direction B's clean head `1a47ab1604e66a715682a16af34a42c25e804133` contains 1,114
lines across nine files: flattened short cell presentations, filtered arrow-colimit comparison,
arbitrary attachment transport, strict selected-cell data, and strict-morphism rigidity. Its
2,672-job build, all nine warning-fatal replays, native LocalAxioms **527/0**, exact-base lint
**527 declarations/13 linters/no findings**, focused isModule **9/9**, 15 standard-only axiom
reports and spans pass. The coordinator inspected the exact report and statements but did not rerun
that full receipt for this incomplete checkpoint.

Direction A's preserved head `cbf925d77ff22388f3d17d6e65400ed34c60b226` contains short
presentations, filtered arrow colimits and pushout associativity, but no base extension or filtered
exhaustive family. Its `Under.pushout` projection/naturality and colimit-cocone elaboration failures
are preserved verbatim in `A_OBSTRUCTION.md`.

Neither is Corollary 8.7.7. B still lacks terminal-cell stabilization and bounded/cofinal limit
cases. Its strict staged-union attempt also has a concrete coherence problem: `union` selects a
member with `Classical.choose`, while `toUnion` uses the caller's member, so cell sets and attachment
witnesses do not align. The incomplete declarations were removed rather than hidden. B was asked
to continue only toward coherent strict union, filteredness and exhaustion, not more short/strict
packaging. No acceptance, full PGM result, full verifier, external CI, push or PR is claimed.

## Final Direction B report and verdict

The later report at `c984344e8655b6e21157d83306dee50ff4dbec67` repairs the earlier strict-union
witness alignment using filtered common successors and proves stabilization and coverage comparison
lemmas. It still does not construct a filtered exhaustive bounded family: filteredness is an
assumption of the union, and the strict cutoff has concrete generator mismatches. The coordinator
rejected the report as a target solution after inspecting those exact sources and errors. See
`B_FINAL_OBSTRUCTION.md`. The swarm ended exhausted; the helper head remains preserved but was not
accepted or integrated.
