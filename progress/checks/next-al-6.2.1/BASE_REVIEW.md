# AL §6.2.1 — supplier integration review

Exact base: `7b7744f215b7f7f361fce5383e082c3120c0e9c4` on
`integrated/al-preimage-suppliers`.

## Ancestry and conflict reconciliation

AL §6.1.1 `b6daf0449b8ad803c7b4bd229e9ca5e58a39ac4f` was not an ancestor of AL §5.1.3
integration `5f49f24ebe36f92487f2e7ff5a37227e02d9dd65`; their merge base was
`acc4df3b149481dc82c441d5709f5221ef8b31c3`. Merge
`dd890133fd8a9ee5891528bb4c79c174cf6d1d31` combines programme
`0bf468b4b75114d956e9efea5e3ae31c8d5a2689` (which contains AL §6.1.1) with that AL §5.1.3 head.
Current public #70400 head `1e9295edf92ff9af112b2ed607ed8cde64dfb9d0` was then cherry-picked
cleanly as `7b7744f215b7f7f361fce5383e082c3120c0e9c4`.

Five merge conflicts were resolved with the current canonical versions: homotopy extension,
pointed endofunctors, inserter algebras, factorization, and weak factorization systems. This
preserves the current public #70400 layout and the newer canonical `FactorizationData`/product
API rather than restoring old-local parallel definitions. Original branches and suppliers are
unchanged. Three unrelated upstream whitespace warnings were left untouched; the resolved paths
pass `git diff --check`.

The accepted AL §6.1.1 files in the merged tree include the later programme repairs, not only the
older `b6daf0449b8…` text. The final gate checks them against programme `0bf468b4b75…`; the
strict/pseudo and forgetful-limit files are checked against the accepted AL §5.1.3 side, and the
three updated supplier files against #70400 `1e9295edf9…`.

## Live supplier state

Upstream main was fetched at `3ce8edf408412d482e05216b92902dc284404891`. #67569 landed there as
`b328f83c982…` (the original head was rebased, so the API's `merged=false` is not evidence that it
is absent). Both isofibration files are byte-identical between current main and the local supplier
integration. #70400 is still open and advanced from `5a134a36e7…` to `1e9295edf9…`; the latter
changes three equifier/algebra files and is included in this base.

## Exact-head gate

Driver: `.scratch/next-al-6.2.1/base-review.sh`; raw logs:
`.scratch/next-al-6.2.1/logs/`.

- Exact clean head, merge ancestry and accepted source hashes: pass; no conflict markers or
  forbidden constructs in the checked modules.
- One sixteen-module `--wfail` build: **3,082 jobs, pass**.
- All sixteen exact-source warning-fatal replays: pass.
- Existing AL §6.1.1 consumer: **28** standard-only axiom reports and all nine concrete witnesses.
- Both strict/pseudo consumers: **16** standard-only reports, including the explicit-binder form.
- Combined forgetful creation and Q3 consumers: **16** standard-only reports.
- Native LocalAxioms over all sixteen modules: **875 declarations, zero violations**.
- Actual long-line check: pass. Target declaration-span maxima are 38, 39, 44, 46, 41, 13, 34,
  29 and 26, so the overall maximum is **46**.
- Disk: about **21 GiB free**, with the 15-GiB start check before every build/replay and the 10-GiB
  floor satisfied. Final worktree clean.

The first driver stopped before any build because it compared an AL §6.1.1 module with the older
pre-repair `b6daf0449b8…` hash. It was corrected to check the current programme repair state and
then to include the new #70400 head. No Lean failure occurred in that initial stop.

No full verifier, full-library build, external CI, push, PR, issue or comment is claimed. This is a
local integration of unmerged results and not a stacked submission.
