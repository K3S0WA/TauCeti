# AL §6.2.1 — strict-pullback route coordinator acceptance

Base: `7b7744f215b7f7f361fce5383e082c3120c0e9c4`.
Accepted head: `0d6ba1bab43d42335d18556933646ed64bde4ce6` on `al/accessible-preimage`.
Only changed file: `TauCeti/CategoryTheory/Presentable/InverseImageAccessible.lean`, **+192/−0**.
Source SHA-256: `f5e6e9c3733667334cf116b12398f9867da42a9374b9c29835099f3a8e832925`.

The module constructs the canonical equivalence of `(P.inverseImage F).FullSubcategory` with
`StrictCategoricalPullback F P.ι`, proves it full, faithful and essentially surjective, and composes
the resulting equivalence with the accepted strict/categorical-pullback equivalence. Repleteness
of `P` supplies the inclusion's isofibration. Accessibility of the categorical pullback is
transported back through the composite equivalence.

The final `isAccessible_inverseImage` returns both cardinal-free accessibility and an existential
regular cardinal with inverse-image filtered-colimit closure. The accessibility proof takes a
maximum of the given closure and ambient-accessibility cardinals; the closure conclusion takes a
maximum of the given closure and functor-accessibility cardinals. The latter consumes Mathlib's
existing inverse-image closure instance rather than duplicating it.

## Independent exact-head gate

Coordinator driver: `.scratch/coordinator-review-smy51h73k-m1/review.sh`; raw logs in the adjacent
`logs/` directory. The exact committed worktree and member snapshot were clean and byte-identical.

- Changed-module `--wfail` build: **2,966 jobs, pass**.
- Exact-source warning-fatal replay: pass.
- Ordinary consumer with `Type 0`, `P = ⊤`, identity functor and a genuine `PUnit` preimage object:
  both equivalences compute on the first component, the final theorem applies, and actual `ℵ₀`
  closure is inferred. **13 standard-only axiom reports**.
- Q3 consumer: the accessible-embedding premise implies repleteness by the existing Mathlib lemma;
  one standard-only report.
- Native LocalAxioms: **19 declarations, zero violations**.
- Exact-base scoped lint: **+192/−0, 19 declarations, 3 documentation checks, 13 environment
  linters, no findings**.
- Actual long-line check passes; nine declaration spans have maximum **36**; the file has 192 lines.
- Disk remained about **21 GiB free**, with all build/replay start gates and the 10-GiB floor met.

Current upstream main was fetched at `017645e1e702a05c75900a92601120c608b8fde3`; relevant-tree
exact-name searches and the canonical-path check found no duplicate. Fresh open-PR exact searches
for `inverseImageCategoricalPullbackEquivalence` and `isAccessible_inverseImage` returned zero.

The Q1–Q5 review is in `QUALITY.md`. No full verifier, external CI, push, PR, issue or comment is
claimed. The direct pseudopullback route remains under review; at most one canonical route will be
integrated. This acceptance is local and not a stacked submission.
