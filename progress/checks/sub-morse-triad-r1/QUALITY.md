# Quality pass — TauCeti#70404 repair

- **Branch:** `repair/sub-morse-triad-r1-review` (new; original `pr/sub-morse-triad-r1` remains at `ed2608ce0d7269125be64b0848b5d3775758aec5`).
- **Exact head:** `0b4c775a26ae89ecbef541cb9086d6c72f160385`.
- **Exact upstream base:** `8595e2c236b64191c0b6e0b6f8cb527b70c54db9`.
- **Diff:** six `TauCeti/` files, +638/-1; no other path or ref changed.

Quality pass:
- Q1 Mathlib duplicates: checked — exact-name and related-API searches found no duplicate of the interpolation characterizations, interior chart-germ identity, support-difference eventual equality, or interior extension. The repair uses `IsLocalDiffeomorphAt.contMDiffAt_comp_iff` and mirrors, rather than duplicates, `ContMDiff.extend_zero_of_tsupport_subset` for the distinct interior charted-space instance.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — upstream `8595e2c236b` has none of the new declaration names. Live GitHub issue-search API checks at 2026-12-26T13:24Z found only open PR #70404 itself for `exists_isTriadFunction_isExcellent` (`total_count=1`, `incomplete_results=false`), and zero results for `one_sub_mul_add_mul_one_sub_eq_zero_iff` and `extend_zero_of_tsupport_subset_interior`. The duplicate declarations within #70404 are removed by this repair.
- Q3 Hypotheses: checked — the seed now needs only `SigmaCompactSpace W`, with local compactness supplying normality; the direct endpoint-fibre proof avoids the compact-only shortcut. Interior Morse equivalence needs smoothness only on the interior, and the boundary-height critical-point lemmas need only first differentiability. Closed disjoint ends are necessary for continuous exact endpoint fibres, and the boundary-union equation is the triad condition. Compactness remains where the approximation/separation API requires it; no stronger minimality assertion is made.
- Q4 Section variables: checked — unnecessary hypotheses are omitted explicitly, and exact-base lint passes with no unused-section/argument findings.
- Q5 Proofs of at most 50 lines: checked — conservative whole-declaration maxima are 24, 30, 17, 41, 49 and 29 lines for the six files in the order below. The actual `long_lines.py` check also passes.

Files (upstream numstat):
- `TauCeti/Algebra/Order/Ring/Basic.lean`: +31/-0.
- `TauCeti/Geometry/Manifold/Boundary/Interior.lean`: +37/-0.
- `TauCeti/Geometry/Manifold/Morse/Interior.lean`: +66/-0 (new, 66 lines).
- `TauCeti/Geometry/Manifold/Morse/Triad/Basic.lean`: +38/-1.
- `TauCeti/Geometry/Manifold/Morse/Triad/Existence.lean`: +454/-0 (new, 454 lines).
- `TauCeti/Topology/Algebra/Support.lean`: +12/-0.

Exact-head checks on `0b4c775a26ae89ecbef541cb9086d6c72f160385`:
- Six-module `lake build --wfail`: PASS, 12,772 jobs.
- Six warning-fatal exact-source replays: PASS.
- Scoped lint against `8595e2c236b64191c0b6e0b6f8cb527b70c54db9`: PASS; 218 declarations, 13 environment linters, no findings.
- Native `LocalAxioms`: PASS; 223 declarations, zero violations.
- Two ordinary-import consumers outside the library: PASS; all printed dependencies are only `propext`, `Classical.choice`, and `Quot.sound`.
- Forbidden-construct scan, source hashes, clean status, diff check, line lengths and declaration spans: PASS.
- Disk checks were made before every build/replay/lint/verifier; observed free space stayed between 19 and 17 GiB, with 17 GiB at the final check.

No full verifier or external CI was run or claimed. No push, PR, issue or comment was made. No `sorry`, new axiom, `native_decide`, `set_option`, anonymous example, library Consumer/Checks/Examples file, collar result or gluing result was added.
