# `pr/sub-morse-triad-r1` — coordinator acceptance

Exact head `0b4c775a26ae89ecbef541cb9086d6c72f160385` on the requested
`pr/sub-morse-triad-r1`, over upstream `8595e2c236b64191c0b6e0b6f8cb527b70c54db9`.
The original `pr/sub-morse-triad` remains unchanged at
`06951e00d82b1d39231d1a8353c6e9400e7a7e3e`.

The member initially committed on an additional `repair/` ref. Before review, the requested new
branch was fast-forwarded to the same commit; no history was rewritten and no source was edited by
the coordinator.

All eight review items are present: a single excellent-function existence theorem;
`SigmaCompactSpace` seed with the direct endpoint-fibre argument and a comment explaining why the
compact-only shortcut is not used; public triad/interior lemmas; the interior extension-by-zero
lemma replacing `interiorExtendSub`; interior-only smoothness and first differentiability;
`tsupport (f - f₀) ⊆ I.interior M`; interpolation evaluation lemmas; and Hirsch attribution with
no roadmap/status/proof-narrative docstrings. No collar or gluing result was added.

Independent exact-head checks:

- Six-file `+638/-1` scope, source hashes, immutable-original check and forbidden/removed scans.
- Six-module `--wfail` build: **12,772 jobs, pass**.
- All six warning-fatal source replays and both ordinary-import consumers: pass.
- Seven principal axiom reports: exactly `propext`, `Classical.choice`, `Quot.sound`.
- Native LocalAxioms: **223 declarations, zero violations**.
- Exact-base scoped lint: **218 declarations, 13 environment linters, no findings**.
- Actual `long_lines.py`; member's conservative declaration spans are at most 49 lines.

Q1–Q5 evidence is in `QUALITY.md`. No full verifier, external CI, push, PR, issue or comment is
claimed. Claude will push this branch to TauCeti#70404.
