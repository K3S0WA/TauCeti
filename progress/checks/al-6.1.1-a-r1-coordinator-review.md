# AL §6.1.1 Direction A — first-head Q5 rejection

Rejected first candidate `492bfcf5699475a96805eedf6c7a119ced1fa853` for correction, not for a
mathematical gap. All 19 cardinal-free results and all nine explicit consumers were present, and
the direct uniformization argument was source-faithful.

Coordinator replay passed exact hashes/scope, actual `long_lines.py`, the **2,896-job --wfail**
build, all six source replays, **28** allowed-only ordinary-import reports and all consumers,
native LocalAxioms (**216 declarations/zero violations**), and focused six-module `isModule`.
The conservative declaration-span audit then failed: in
`Limits/Shapes/Pullback/Categorical/AccessibleLimits.lean`, `π₁_isAccessible` (lines 795–845) and
`π₂_isAccessible` (lines 846–896) each span **51 lines**, including following documentation under
the established coordinator convention. The member's declaration-only convention reports 50.
The 50-line conservative gate was not weakened. Exact-base lint and final manifest remain to be
run on the corrected head.

The short coordinator launch was recorded as MISTAKES.md entry 283; it was not a candidate
failure. Direction B is already accepted. No integration is selected and no full verifier or
external CI is claimed.
