# GT1.2.07 Direction B — delivery review

Both smooth-embedding candidates were independently accepted. B
(`9aff98b9791635d10ae18a9ace15a661b5e1bfd1`) was selected because its general side-of-bicollar
theorem and model-change lemmas are at the canonical abstraction level, with a separate ordinary
`Examples` consumer and effectively the same diff size as A's specialized proof. A
(`3d0ab34219f22dc31e1290cec4a239f8e7749775`) remains an accepted smaller-footprint local
alternative and is not stacked.

B's independent five-module replay, **10,982-job** build, ordinary consumer, direct axiom reports,
native check (**136 declarations, zero violations**), and scoped lint-only check passed. Its full
verifier then passed all six stages: cache-mathlib 6s, cache-tauceti 11s, build 204s, test 45s,
lint 395s. Receipt `9aff98b97916-20261222T115959-4hwmj47j` is `ok=true`, `complete=true`,
`dirty=false`, names exactly the five selected modules, and records 80,242 module opt-ins. This is
complete local verification, not external CI.

The verifier began with 76.014 GiB free and had a one-minute disk watchdog; its lowest recorded
reading was 18.091 GiB, above the 10-GiB stop threshold. Although intended as a background job,
the invocation was again mistakenly made in the foreground; this process error is recorded and
must not be repeated. All target artifact families and the receipt were preserved before the
full-build tree was deleted.

Final tree is `d2576eff625b2243949b8a40081cbda22c6cd1ab`. Patch SHA-256 is
`7df468bf2ac893069ebb4a0de18b51f9520d5965a5c5ca0b3fe7ad276d5420ab`; index-only reconstruction
reproduced that tree. The Q1–Q5 PR description validates `description OK`; its SHA-256 is
`8eb55a45d385f198e8734bd93b1a488d1cbd94c58be5f85f7aec15bc458b489c`.

Disk cleanup removed only replay/build outputs and clean detached verification checkouts after
confirming complete receipts and preservation of their exact commits on selected branches (or the
public PR head for 63040). No source branch, commit, receipt, backup bundle, active worktree or
canonical shared cache was deleted. No push, PR, issue, comment, external CI or `SUBMISSIONS.md`
entry was made. This is a complete local delivery package only.
