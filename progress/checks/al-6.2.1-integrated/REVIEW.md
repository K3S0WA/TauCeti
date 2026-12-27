# AL §6.2.1 — integrated coordinator acceptance

Base: `7b7744f215b7f7f361fce5383e082c3120c0e9c4`.
Selected and integrated head: `1fc9cbd0b80e849b5f97b22c9633ea7607a2dc47` on
`integrated/al-preimage-suppliers` (also the exact head of `al/accessible-preimage-direct`).
Only new library file: `TauCeti/CategoryTheory/Presentable/AccessiblePreimage.lean`, **+189/−0**.
Source SHA-256: `1e3134dca068c09ef1c5fdbd1437c4b76fa30796453808397a6362778547c13a`.

The strict-pullback alternative is independently accepted at
`0d6ba1bab43d42335d18556933646ed64bde4ce6` and remains preserved on `al/accessible-preimage`.
The direct route was selected because it constructs the pseudopullback equivalence directly, is
slightly smaller, exposes a separately minimized closure-only theorem, includes a genuine
non-repleteness counterexample, and does not need the strict-pullback detour. No strict-route file
was integrated and no aliases were added.

## Selected construction

`toCategoricalPullback` sends a preimage object to its underlying object, its image, and `Iso.refl`.
The inverse uses `P.prop_of_iso X.iso.symm X.snd.property`, so repleteness occurs only in the
backward direction. The unit and counit are coherent, giving
`inverseImageCategoricalPullbackEquivalence` directly.

`isAccessibleCategory_inverseImage` transports the accepted categorical-pullback accessibility
theorem through that equivalence. A common regular cardinal sharply above the `F`, `P`-closure and
ambient-`M` witnesses supplies both `F` and `P.ι` accessibility. The independent
`exists_isClosedUnderCardinalFilteredColimits_inverseImage` needs only `F.IsAccessible` and the
existential closure of `P`; it uses the existing Mathlib inverse-image closure instance. Their
conjunction is the full cardinal-free roadmap conclusion with no residual cardinal or smallness
premise.

The Q3 consumer constructs a two-object indiscrete category with only `zero` selected and a
one-point source mapped to `one`. Without repleteness, the inverse image is empty while the
categorical pullback is nonempty, so no equivalence exists.

## Independent and integrated exact-head gates

Both the direct candidate gate (`.scratch/coordinator-review-smy51h73k-m2/`) and the integrated
ref gate (`.scratch/integrated-al-6.2.1/`) passed on the same exact clean commit:

- One changed-module `--wfail` build: **2,884 jobs**.
- Exact-source warning-fatal replay: pass.
- Ordinary `Type`/identity/top consumer with a genuine `PUnit` preimage object and actual `ℵ₀`
  closure: **9 standard-only axiom reports**.
- Q3 non-repleteness counterexample: **4 standard-only reports**.
- Native LocalAxioms: **25 declarations, zero violations**.
- Exact-base scoped lint: **+189/−0, 25 declarations, 3 documentation checks, 13 environment
  linters, no findings**.
- Actual long-line check passes; nine declaration spans have maximum **27**; file length 189 lines.
- Disk stayed about **19–21 GiB free**, with all start thresholds and the 10-GiB floor met.

The strict alternative independently passed a **2,966-job** build, 13 principal + 1 Q3 reports,
native **19/0**, exact-base lint **19 declarations/no findings**, and spans at most **36**; see
`checks/al-6.2.1-strict/`.

Current upstream main `017645e1e702a05c75900a92601120c608b8fde3` and fresh open-PR exact searches
have no duplicate names or canonical path. No full verifier, external CI, push, PR, issue or
comment is claimed. This is local integration on unmerged suppliers, not a stacked submission.
