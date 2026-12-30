# Direction B (GT3.2.03–GT3.2.06) — final verification report

## Outcome and exact state

**The full Direction B bundle is complete.** The new module proves the smooth-adjoint
characterization of `Diffeomorph.ofSmoothFamily`, the `exp(i|t|)z` counterexample, compact-open
coarseness, and strictness using the oscillating circle families with derivative `iz`.
There is no `sorry`, custom axiom, `native_decide`, `set_option`, weakened statement, or use of
GT3.2.14 or any §3.3 row.

- Worktree: `verify-gt-smooth-family-topology`.
- Branch: `gt/smooth-family-topology`.
- Exact committed head: **`47b20af9761404d5ed9bde459c483d2190d635f0`**.
- Parent/exact base: **`addc90d241877d5c6b91cbe09b4d502bc85bd91c`**.
- Tree: **`ab9b0a4f7ce972de65e6bfd1ae25a35ed7558548`**.
- Author: `K3S0WA <40498367+K3S0WA@users.noreply.github.com>`.
- Diff: **+568/−0**, only `TauCeti/Geometry/Diffeomorphism/SmoothFamily.lean`.
- Source SHA-256:
  `8de3b583c2f8b8c118b6d46619e45688c626f192d9a01f09447f0431d8733895`.
- Final worktree status: clean; `final-git-status.log` is empty. The exact parent is the assigned
  upstream commit. No other file was edited.

No full-library build, full verifier, push, PR, issue, comment, collar/gluing work, other roadmap
row, TauCetiRoadmap#285 activity, dependency-pin edit, lakefile edit, script edit, `.github` edit,
or coordinator-record edit was made. Bundle 3 was not started.

## Mathematical interface

`Diffeomorph.ofSmoothFamilyEquiv` is an equivalence between jointly smooth diffeomorphism
families and continuous maps with jointly smooth adjoints. `continuous_adjoint` uses continuous
uncurrying. `absRotationFamily` is a continuous `ℝ → Diff(Circle)` with the prescribed formula,
and `absRotationFamily_notMem_range_ofSmoothFamily` proves it is not in the image.

`SmoothFamily.jointWeakWhitney_le_compactOpen` proves the positive comparison using the existing
curry/evaluation API. `not_continuous_adjoint_compactOpen_circle` proves the inverse comparison
is not continuous, and `jointWeakWhitney_lt_compactOpen_circle` states strictness. The oscillation
is indexed by `k+1`; `oscillatingPhase_exp` gives the exact sine formula,
`hasDerivAt_oscillatingRotationFamily_zero` gives derivative `iz`, and
`tendsto_ofSmoothFamily_oscillating` gives compact-open convergence to the identity.

## Final-head checks

Every check below ran after the commit, at the exact head above, with the pinned wrapper
`repo/.skill/tauceti-contribute/scripts/tauceti.py`, absolute paths, and `TMPDIR` under this
report directory. At least 15 GiB was available before the builds/lint (20 GiB at final build);
no full build or full verifier was run.

| Check | Result | Evidence |
|---|---|---|
| Changed module and direct importers | `lake build --wfail TauCeti.Geometry.Diffeomorphism.SmoothFamily` succeeded (10,336 jobs including dependencies). A source scan found **zero** direct importers outside the changed module, so none was omitted. | `build-final.log`, `direct-importers.txt` |
| Changed-source warning-fatal replay | `lake env lean -DwarningAsError=true <absolute SmoothFamily.lean>` succeeded with empty output. | `replay-source-final.log` |
| Ordinary-import consumer | Warning-fatal success; imports only the new module, checks all 29 public signatures, adjoint continuity, both formulas, derivative, and principal axiom reports. | `Consumer.lean`, `consumer-final.log` |
| All-public standard-only axioms | All 29 reports contain only `propext`, `Classical.choice`, and `Quot.sound`. | `PublicAxioms.lean`, `public-axioms-final.log` |
| Scoped native ownership/axioms | One changed module and 7,192 dependency modules checked; no duplicate ownership. All 72 declarations, including private helpers, are within the standard allowlist. | `NativeAxioms.lean`, `native-axioms-final.log` |
| Scoped native module system | The changed module's compiled artifact has `isModule = true`. | `NativeModuleSystem.lean`, `module-system-final.log` |
| Exact-base scoped lint | `lake lint -- --base addc90d…` succeeded: one changed module, 72 declarations, 16 documentation checks, 13 environment linters; source/import/header/shim/dot-notation checks passed. | `lint-final.log` |
| Declaration spans and line lengths | All 50 declarations have span at most 48; no source line exceeds 100 characters. | `declaration-spans.log`, `long-lines.log` |
| Forbidden constructs | No `sorry`, custom axiom, `native_decide`, `set_option`, or anonymous example found. | `forbidden-constructs.log` |
| Diff/worktree hygiene | Only the assigned `TauCeti/` file is changed; diff check and clean status recorded. | `final-files.txt`, `final-numstat.log`, `git-diff-check-final.log`, `final-git-status.log`, `final.diff` |
| Exact files and hashes | Head, parent, tree, source and external-file hashes recorded. | `final-head.txt`, `final-parent.txt`, `final-tree.txt`, `final-hashes.txt` |

## Reuse, quality, and safety

`reuse-searches.log` records name and statement searches in current Tau Ceti, exact-base Tau
Ceti, and pinned Mathlib. The existing `continuous_manifoldWeakWhitneyCurry` is reused; a local
duplicate was removed. Fresh open-PR searches for eight distinctive public names returned zero
hits (`open-pr-search.json`), supplementing the launch's zero-hit `ofSmoothFamily` and
`GT3.2.06` searches. This is exact-name/statement evidence, not an exhaustive download of every
open PR diff.

`QUALITY.md` supplies Q1–Q5 for all public and private declarations.
`STATEMENT-AUDIT.md` compares each result to the roadmap, and `SELF-REVIEW.md` records the API,
reuse, naming, proof, and fidelity passes.

The safety bundle was refreshed after the accepted commit and passed installed `git bundle
verify`: size 10,161,552 bytes, SHA-256
`0ba9f40b839e2f0903a463a9a900396641ab96a3f1bbc20cc3f7b0aae0cbb450`. It contains
`47b20af…`; Direction A and the parked GT3.2.14 branch remain deferred. Evidence is in
`backup-refresh/refresh.log`, `installed.json`, and `installed-verify.log`.

## Remaining gaps

There is **no mathematical or target-fidelity gap** in GT3.2.03–GT3.2.06 and no partial/helper
substitute. The only evidence limitation is the scoped, non-exhaustive open-PR diff coverage.
No external CI result is claimed.
