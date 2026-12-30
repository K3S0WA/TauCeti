# Final round-3 pre-review report

## Committed state and scope

* Worktree/branch: `verify-well-order-wfs-r3` / `pr/sub-well-order-wfs-r3`.
* Final exact head: **`d809336bac9afbdbd87106fc86d6a53694952354`**.
* Exact review base: `454fb9bf9e66b47ee768e8cc4761c5f3cf6741db`.
* Starting merged head: `b9346797534075b955d8c4702af692c12af0c763`; accepted r2 parent:
  `4bd98570ee98e0956e2e7b08841fe3c7a626991f`.
* Worktree is clean (`final-git-status.log` is empty). Final author:
  `K3S0WA <40498367+K3S0WA@users.noreply.github.com>`.
* Exact-base diff: **+2337/−0 across nine files**, all under `TauCeti/`; no dependency or pin edit.
  `final.diff` has SHA-256
  **`90d3556763673c1a65251efa651b1b0626c5af6cedfbc521f4a4dc04db6393a6`**.
  `git diff --check` passed with empty `git-diff-check-final.log`.

The final statements remain `hasFactorization_reedyLeft` and
`isWeakFactorizationSystem_reedyLeft`, for `reedyLeft ⊤ L` and levelwise `R` on a possibly empty
well-order. `FactorizationOn` and `LiftOn` are namespaces only; actual data are canonical
`CategoryTheory.Factorisation` and `CommSq.LiftStruct`. There is one general restriction operation
per structure and one generalized gluing construction per presheaf. Eleven primary findings were
adopted in full, two in part, and two rejected with actual error logs. No compatibility structure or
forwarding module was added.

Notation below:

```sh
R=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-well-order-wfs-r3
S="$R/.scratch/well-order-wfs-r3"
BASE=454fb9bf9e66b47ee768e8cc4761c5f3cf6741db
TC="$R/.skill/tauceti-contribute/scripts/tauceti.py"
export TMPDIR="$R/.scratch"
```

Every Lean/Lake invocation used `tauceti.py --repo "$WT"`; none used system Lean. Disk space was
recorded before builds (`df-final-build.log`, `df-lint-final.log`): 17 GiB was available, above the
15 GiB threshold. The existing cache and package symlink were preserved.

## Final build and actual direct importers

The final 12-module warning-fatal build (`build-final.log`, status 0) used:

```sh
python3 "$TC" --repo "$WT" lake build --wfail \
  TauCeti.CategoryTheory.NatTrans \
  TauCeti.AlgebraicTopology.Reedy.WellOrder.Latching \
  TauCeti.AlgebraicTopology.Reedy.WellOrder.Interval \
  TauCeti.AlgebraicTopology.Reedy.WellOrder.Lifting \
  TauCeti.AlgebraicTopology.Reedy.WellOrder.Recursion \
  TauCeti.AlgebraicTopology.Reedy.WellOrder.Factorization.Basic \
  TauCeti.AlgebraicTopology.Reedy.WellOrder.Factorization.Recursion \
  TauCeti.AlgebraicTopology.Reedy.WellOrder.Factorization.Assembly \
  TauCeti.AlgebraicTopology.Reedy.WellOrder.WeakFactorizationSystem \
  TauCeti.CategoryTheory.Functor.KanExtension.Stage.Recovery.Basic \
  TauCeti.CategoryTheory.ObjectProperty.Equifier \
  TauCeti.CategoryTheory.Shift.CommShift.Two
```

Result: `Build completed successfully (3054 jobs).` These jobs include dependencies, not a
full-library build. `direct-importers-final.log/.json` recomputed imports across **104,558** Tau Ceti
source files. All nine changed modules and every actual direct importer are covered. The three direct
importers outside the changed set are exactly `KanExtension/Stage/Recovery/Basic`,
`ObjectProperty/Equifier`, and `Shift/CommShift/Two`. No Tau Ceti module directly imports
`WeakFactorizationSystem`.

## Focused verification

Every row below ran against the final committed head.

| Check | Exact command shape | Result and evidence |
|---|---|---|
| Nine changed-source replays | For each module in `changed-modules.txt`, `python3 "$TC" --repo "$WT" lake env lean -DwarningAsError=true "$WT/<module/path>.lean"` | All status 0 with empty logs: `replay-CategoryTheory-NatTrans-final.log`, `replay-AlgebraicTopology-Reedy-WellOrder-{Latching,Interval,Lifting,Recursion}-final.log`, and the four Factorization/final-module logs. |
| Ordinary external consumer | `python3 "$TC" --repo "$WT" lake env lean -DwarningAsError=true "$S/ConsumerWellOrder.lean"` | Status 0, empty `consumer-final.log`. Checks canonical data, both lift triangles, general restriction, identity/segment gluing and all component/map equations, and both final results at `Fin 2`/`Fin 0` on `Type 0`. |
| Other ordinary external files | The same `lake env lean -DwarningAsError=true` command on `CoreStructures.lean`, `CoreGlue.lean`, `CheckCocone.lean`, `CheckNatIso.lean`, `PublicAxioms.lean`, `SignaturesPublic.lean`, and all six `signatures/*-Private.lean` files | All status 0. Core/consumer logs are empty; `#check` files contain only their requested signatures. `public-axioms-final.log`, `signatures-public-final.log`, and `signatures/*-Private.log` are the final outputs. |
| Exact-base scoped lint | `python3 "$TC" --repo "$WT" lake lint -- --base "$BASE"` | Status 0, `lint-final.log`: exact base; 9 modules, **394 declarations**, 42 documentation checks, **13 environment linters**; +2337/−0 across 9 files. |
| Scoped native ownership/axioms | `AXIOMS_ONLY_MODULES="$S/changed-modules.txt" python3 "$TC" --repo "$WT" lake env lean -DwarningAsError=true --run "$S/AxiomsWellOrder.lean"` | Status 0, `native-scoped-axioms-final.log`: no duplicates across **3,124 dependency modules**; 394 local declarations; only `propext`, `Classical.choice`, `Quot.sound`. |
| Focused module-system check | `python3 "$TC" --repo "$WT" lake env lean -DwarningAsError=true --run "$S/ModuleSystemWellOrder.lean"` | Status 0, `module-system-final.log`: all 9 compiled artifacts have `isModule = true`. |
| Public axiom reports | `python3 "$TC" --repo "$WT" lake env lean -DwarningAsError=true "$S/PublicAxioms.lean"` | Both final results, the nonempty factorization instance, and the lifting theorem each report only the three allowed axioms (`public-axioms-final.log`). |
| Lead script | `TC_REPO="$WT" TC_MAIN="$BASE" ML_REPO="$WT/.lake/packages/mathlib" ML_REV=HEAD python3 "$S/review.py" HEAD "$BASE"` | Status 0, `review-final.log`: intended nine-file scope; no missing docstring/name, silent-unfolding, long-proof, or long-step lead. Remaining public/private/exposure/repeated-block leads have explicit dispositions. |
| Official long-line checker | `python3 <CHECK> <nine absolute changed sources> <all 15 remaining absolute external Lean files>` | Status 0, `long-lines-final.log`. `<CHECK>` is `/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/.cache/uv/archive-v0/GX8ypCkFD7vUdtsf/tauceti_tools/assets/scripts/long_lines.py`. |
| Declaration spans | `python3 "$S/declaration_spans.py" <nine absolute changed sources>` | Status 0, `declaration-spans-final.log`: per-file counts **4, 9, 32, 15, 29, 28, 7, 28, 2** (**154 total**); maxima **37, 22, 27, 26, 36, 48, 29, 49, 22**. |
| Independent character count | Python `len` on every line of the same 24 files | `character-lines-final.log`: 9 changed + 15 external files, **0 overlong lines** at 100 characters. |
| Forbidden constructs / diff hygiene | Comment-stripping Python token scan; `git -C "$WT" diff --check "$BASE"..HEAD`; `git -C "$WT" status --porcelain` | Empty `forbidden-constructs-final.log`, `git-diff-check-final.log`, and `final-git-status.log`. No `sorry`, `native_decide`, new axiom, `set_option`, or `nolint` in executable code. |

The final external set contains 15 Lean files. Exploratory `CheckOrderIso`, `CheckRelIso`, and
`PrintOrderIso` sources were removed from that set after their unknown-identifier/`set_option`
results; their original reuse-investigation logs remain. Every remaining external file was replayed
as shown above, with the two native checkers run only through `--run`.

## Signature, declaration, and reuse evidence

* **154 source declarations:** 85 public and 69 private. The public inventory includes three
  unchanged declarations in `CategoryTheory/NatTrans.lean`; the exact-base PR additions are 82 public
  and 69 private declarations. The 394 environment count includes generated declarations.
* **Exact signatures:** 85 public blocks in `signatures-public-final.log` and 69 private blocks in
  `signatures/*-Private.log`, all replayed with warnings as errors. Long private names are opened in
  the external replay files solely to keep every external line at most 100 characters; the printed
  types are the exact elaborated types.
* **Focused final searches:** `reuse-final.json/.log` contains **302** declaration statement, long-
  proof goal, and `have` searches, plus six dual/parallel-family searches in the log. No focused
  statement fragment had a Mathlib hit.
* **Complete-expression searches:** `reuse-complete.json/.log` contains **436** whitespace-flexible
  multiline queries over full current Mathlib and Tau Ceti: 154 complete statements, 94 long-proof
  goals, 72 genuine top-level `:=` proof bodies, 57 `have` statements, 57 `have` proof terms, and two
  defining predicates. All 436 have their expected current-source self-hit. The old count of 458
  included 22 partial field fragments from `where` constructions misidentified as whole proof terms;
  those fragments are no longer claimed as proof searches. Seven queries have generic Mathlib hits:
  `: Prop`, `(rfl)`, local identifiers, or `Category.comp_id _`; both defining predicate bodies have
  no Mathlib hit. D148–D151 now include the full `ExtendsPrefix (I := I) (J' := J') …` statement.
* **Exact base:** `reuse-base-final.json/.log` records the same 154 complete `S` statements plus two
  defining-body searches at `$BASE`, using streaming multiline `rg` over an extracted `git archive`.
  D001, D003, and D004 hit their unchanged declarations. D014/D015 also hit generic `: Prop` in
  7,355 base files each; neither defining body has a base hit. No other declaration statement hits.
* **Open PRs, read-only:** `open-pr-enumeration.json` records a complete 30-page enumeration of
  **2,904 current open PRs**. Public diff downloading stopped on HTTP 429 after **49** successful new
  downloads; three responses reported 429 and supplied no `Retry-After`. Together with the existing
  public #74748 diff (`pr-74748.diff`, 124,556 bytes, SHA-256
  `b6c3f761a5e481357ce6c28b020f62e53613e2120ab73ab3f088d564368153a2`), the searched corpus covers
  **50 PRs**, leaving **2,854 uncovered**. `open-pr-search-coverage.json` lists every covered and
  uncovered PR. `open-pr-diff-final.json/.log` searches all 154 complete statements plus two defining
  bodies over source views of these diffs. There are **60** public-#74748 statement self-hits. The
  only non-self statement hits are generic `: Prop` at D014/D015 in nine other covered PRs; their
  defining bodies have no non-self hit. This is **not exhaustive open-PR evidence**, and no global
  no-duplicate conclusion is drawn from it.
* **Quality pass:** `QUALITY.md` has **154 entries for each of Q1–Q5**. Q1 and Q4/Q5 are checked;
  Q2 is explicitly `declined` for exhaustive open-PR coverage, while retaining the completed current
  and exact-base searches. Q3/Q4 enumerate **1,628 top-level argument groups, including 517 instance
  binders**, after correcting the inherited parser to include hypotheses printed as bare arrows. Q5
  uses the fresh 49-line maximum and zero-overlong-line result. `verification-summary.json` records
  the final cross-checks and the incomplete open-PR coverage explicitly.

Search and generation commands were:

```sh
python3 "$S/reuse_final.py"
python3 "$S/reuse_complete.py"
mkdir "$S/exact-base-source.tmp"
git -C "$WT" archive --format=tar "$BASE" TauCeti | tar -x -C "$S/exact-base-source.tmp"
mv "$S/exact-base-source.tmp" "$S/exact-base-source"
python3 "$S/search_base.py"
python3 "$S/enumerate_open_prs.py"
python3 "$S/download_open_pr_diffs.py"   # stopped at HTTP 429; incomplete status recorded
python3 "$S/search_open_pr_diffs.py"
python3 "$S/generate_quality.py"
```

The repaired `reuse_complete.py` finds `:=` and `where` only at top level, outside parentheses,
brackets, braces, strict-implicit/anonymous-constructor binders, comments, and strings. The same
splitter handles `have` statements. Base and open-PR scripts both assert that every main query is
byte-for-byte the normalized complete `S` query in `reuse-complete.json`; neither uses the old focused
fragment selector. D060/D143 and D148–D151 have explicit non-truncation assertions.

The first attempted in-memory normalization of current Mathlib/Tau Ceti plus a base archive was
OOM-killed before producing evidence. It was replaced by streaming `rg` over current and extracted
exact-base sources. `reuse-complete-driver.log`, `reuse-base-driver.log`, `open-pr-enumeration.log`,
`open-pr-download-driver.log`, and `open-pr-search-driver.log` record the actual outcomes, including
the rate-limit stop.

## Review rounds and dispositions

Committed candidates and their lead logs:

1. `1fe3b82f545` — canonical structures, general restriction/gluing, and reuse migration
   (`review-candidate-1.log`).
2. `934bbc977c1` — declaration wrapping (`review-candidate-2.log`).
3. `dd12f9dec50` — shortened corner transport to the 49-line bound (`review-candidate-3.log`).
4. `b5efe2db28b` — documented reduction steps (`review-candidate-4.log`).
5. `d809336bac9` — completed the sibling computation-comment and spacing pass
   (`review-candidate-5.log`, copied to `review-final.log`).

`SELF-REVIEW.md` records the complete criterion-by-criterion pass over correctness, reuse, scope,
attribution, public interface, generality, placement/imports, naming, documentation, proofs, and the
quality pass. `REVIEW-DISPOSITIONS.md` lists every primary finding, including all four rejected
experiments with their actual logs: `order-cocone-reuse-errors.log`,
`object-property-lift-reuse-errors.log`, `new-cocone-reuse-errors.log`, and
`reindex-reuse-errors.log`. No rejected replacement is claimed as adopted.

## Deliverables and limits

* `INTERFACE.md` — pre-proof decisions reconciled with actual final structures, visibility,
  exposure, hypotheses, imports, and consumers.
* `QUALITY.md` — fresh declaration-specific Q1–Q5 for all 154 declarations.
* `SELF-REVIEW.md` — all rounds and all criteria: inspected, found, changed, and remaining reasons.
* `REVIEW-DISPOSITIONS.md` — all fifteen findings and every final lead category.
* `REPORT.md`, `verification-summary.json`, and `final.diff` — exact committed state, commands,
  counts, hashes, direct importers, and evidence.

No full-library build, full verifier, push, PR/issue/comment modification, publication, or external
CI result is claimed. No other repair or roadmap row was started. The connected-fork PR reader could
not read upstream PR #74748 (`github_object_not_found`); read-only public upstream API/diff GETs were
used instead, with no permission changes and no remote writes. The open-PR diff download was stopped
at its first HTTP 429 responses (without `Retry-After`), and no retry or alternate-route workaround
was attempted.
