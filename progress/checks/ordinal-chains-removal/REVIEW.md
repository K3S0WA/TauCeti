# Accessible-limits `OrdinalChains` removal

Integrated head: `45bd855379635e85e6c66e78ed2323f981c9a550` on `integrated/ordinal-chains` and
`programme`, over `336bb7da036ddea0928687fc02acd759971d3602`.

Removed `Presentable/OrdinalChains.lean` imports from all five consumers. Its two wrapper clauses
are replaced directly by `HasCardinalFilteredColimits.hasColimitsOfShape` and
`preservesColimitsOfShape_of_isCardinalAccessible`; the wrapper module itself and its off-limits
history are untouched. AL §1.2.4 and later no longer inherit that ineligible import from these files.

All five modules pass warning-fatal source replay. Native LocalAxioms passes 207 declarations with
zero violations. The integrated worktree passes `--wfail` build and exact-base scoped lint with no
findings. No full verifier or external CI is claimed.
