# GT3.3.01 — final verification report

## Outcome and exact committed state

**GT3.3.01 is complete.** The new module supplies the weak Whitney topology on the existing
`TauCeti.SmoothEmbedding`, its public range/coercion and induced-topology API, and concrete
identity/open-inclusion checks. There is no `sorry`, new axiom, weakened statement, duplicate
embedding type, `Emb` renaming alias, compact-open substitution, or `Diff_c(M)` work.

* Worktree: `verify-gt-embedding-space`.
* Branch: `gt/embedding-space-topology`.
* Exact committed head: **`558e0263c3e747f515a50b18d3d1e89055f30889`**.
* Exact base: `2e8097d2d16d530eb1a2fa9bb49bb23b7007f055`.
* Author: `K3S0WA <40498367+K3S0WA@users.noreply.github.com>`.
* Diff: **+168/−0 in one file**, only
  `TauCeti/Geometry/Manifold/SmoothEmbedding/Topology.lean`.
* No dependency pin, lakefile, script, `.github`, coordinator record, r3 file, other geometry row,
  collar/gluing file, or Roadmap #285 content was changed. No push, PR, issue, or comment was made.

All Lean/Lake commands used the pinned wrapper
`repo/.skill/tauceti-contribute/scripts/tauceti.py` with absolute repository/source paths and
`TMPDIR=repo/.scratch/gt-note24/B/tmp`; no system Lean was used. Disk was 25 GiB available before
the final build and lint, never observed below the required threshold.

## Mathematical interface

`SmoothEmbedding.weakWhitneyTopology` is literally

```lean
.induced toContMDiffMap ContMDiffMap.manifoldWeakWhitneyTopology
```

on the existing bundled structure. The definition is available at every order `n`; its `n = ∞`
instance is exactly the required weak `C^∞` topology. The scope
`TauCeti.SmoothEmbeddingWeakWhitney` selects both this topology and the underlying manifold weak
Whitney map topology. Only the source `N` has a `CompactSpace` assumption. There is no
`CompactSpace M` or boundarylessness assumption.

The module provides:

* injectivity and equality for `toContMDiffMap`;
* `mem_range_toContMDiffMap_iff`, identifying the range with
  `Manifold.IsSmoothEmbedding`;
* induced `IsEmbedding`/`IsInducing`, continuity, convergence, open-set, and neighbourhood-comap
  characterizations;
* continuous evaluation and its bundled `evalAt` computation rule;
* Hausdorff inheritance and the scoped instances;
* a committed identity witness through `SmoothEmbedding.id` and `ContMDiffMap.id`.

The ordinary-import consumer additionally uses the genuine existing `SmoothEmbedding.ofOpens`
constructor. For an arbitrary open subtype `s` with `[CompactSpace s]`, it synthesizes the
embedding-space topology and proves range membership and the pointwise open-inclusion equation,
without compactness of `M`.

## Final-head verification

Every row below ran after the commit, against the exact head above.

| Check | Result | Evidence |
|---|---|---|
| Changed module and actual direct importers | `lake build --wfail TauCeti.Geometry.Manifold.SmoothEmbedding.Topology` succeeded (6328 jobs including dependencies). A scan of 105052 Tau Ceti source files found **zero** direct importers outside the changed module, so none is omitted. | `build-final.log`, `direct-importers.log`, `direct-importers.json` |
| Changed-source warning-fatal replay | `lake env lean -DwarningAsError=true <absolute Topology.lean>` succeeded with empty output. | `replay-source-final.log` |
| Ordinary-import consumer | Warning-fatal success. Imports only `TauCeti.Geometry.Manifold.SmoothEmbedding.Topology`; checks both scoped topology instances, continuity, convergence, evaluation, Hausdorff, identity, and `ofOpens`. | `Consumer.lean`, `consumer-final.log` |
| Full signatures | Warning-fatal `#check @…` replay for all 17 declarations. | `Signatures.lean`, `signatures-final.log` |
| Principal standard-only axioms | All 17 `#print axioms` reports contain only `propext`, `Classical.choice`, and `Quot.sound`. | `PublicAxioms.lean`, `public-axioms-final.log` |
| Scoped native ownership/axioms | One changed module and 5147 dependency modules checked; no duplicate ownership. All 20 declarations in the new module are within the standard allowlist. | `NativeAxioms.lean`, `native-axioms-final.log` |
| Scoped native module system | The compiled artifact for the one changed module has `isModule = true`. | `NativeModuleSystem.lean`, `module-system-final.log` |
| Exact-base scoped lint | `lake lint -- --base 2e8097d2d16d530eb1a2fa9bb49bb23b7007f055` succeeded: one changed module, 20 declarations, two documentation checks, 13 environment linters; source/import/header/shim/dot-notation checks passed. | `lint-final.log` |
| Declaration spans | All 17 changed declarations have span at most 11; the native checkers have maxima 50 and 24. | `declaration-spans.log` |
| Line lengths | Official checker passed; independent count is zero lines over 100 in the changed source and all final external Lean files. | `long-lines.log`, `character-lines.log` |
| Forbidden constructs | Comment/string-stripping scan found no `sorry`, custom `axiom`, `native_decide`, or `set_option`. | `forbidden-constructs.log` |
| Diff/worktree hygiene | Exact-base diff check and clean-status check are recorded separately after report generation. | `final.diff`, `git-diff-check-final.log`, `final-git-status.log` |

The initial lint invocation reached the source-guard pass but exceeded a five-minute tool timeout;
the final identical exact-base invocation completed successfully in about 5.5 minutes. A first
native-runner draft conflicted with the imported verifier's `main`; it was replaced by the
standalone accepted-r3 checker template, scoped to this module. Neither development attempt is
counted as a final verification result.

## Reuse and quality evidence

`reuse-search.json` and `reuse-search.log` contain 45 declaration-specific name and statement
queries across current Tau Ceti, pinned Mathlib, and exact-base Tau Ceti. Statement queries have
no Mathlib hit. Base Tau Ceti has only different-carrier analogues, especially
`Diffeomorphism/Topology.lean`; no existing `SmoothEmbedding` topology or range API was found.

Fresh public open-PR searches returned zero exact hits. The two launch-hit PR diffs #73524 and
#74573 were downloaded and searched with 29 distinctive queries, also with no hit. The coverage
is recorded in `open-pr-search.json`, `open-pr-diff-download.json`, and
`open-pr-diff-search.json`; it is not represented as an exhaustive audit of every open PR.

`QUALITY.md` supplies Q1–Q5 for every added declaration, explicitly notes that there are no
private declarations, audits all elaborated binders, and records the open-PR coverage limit.

## Remaining gaps

There is **no mathematical or target-fidelity gap** in GT3.3.01 and no partial/helper substitute.
The only evidence limitation is the explicitly scoped, non-exhaustive open-PR diff coverage. No
full-library build, full verifier, external CI run, restriction-fibration consequence, or
GT3.3.02+ result is claimed.
