# Quillen r1: exact new-pin preparation

- Upstream main and merge base: `2dff457a7e804ea7005581a0250ae2bf38c2f644`.
- Candidate branch/head: `pr/quillen-adjunctions-r1` at
  `23325fdaa1db8695ed3a283ebbee5bf6301f1c66`.
- Difference from main: **one new 518-line TauCeti file**,
  `TauCeti/AlgebraicTopology/ModelCategory/Quillen.lean`; no other files or dependencies.
- The two branch commits are the original same-topic Quillen patch and its review-r1 patch.
  They do not require any unmerged pull request: their common ancestor with main is exactly the
  selected main above.
- Unchanged source SHA-256: `d14b24213c5e552a77173affe4d4e22d911e495effa2ca08cae26a72566356b5`.
- Original unpublished `7969d70ba4da12eca66b55b026689aa13b3967ab` remains protected under local
  `safety/quillen-r1-old-7969`, in addition to the verified all-local-heads bundle.

## Installed at the matching pins

Lean 4.38.0-rc1 was installed in the project's private toolchain cache; 4.37 was removed first.
The fresh verification worktree contains Mathlib `59eeb892afd065d2c2235b764388c2ea2f47e00b`.
Its cache reports 9,227 downloaded/decompressed files. The Tau Ceti cache is at the selected
upstream main with 77,554 artifacts and reported successful availability verification.

## Checks completed so far

The pinned-wrapper command

`python3 .skill/tauceti-contribute/scripts/tauceti.py --repo ../verify-quillen-r1-4.38 lake build --iofail TauCeti.AlgebraicTopology.ModelCategory.Quillen`

returned 0: **2,062 jobs**, no emitted warnings. The candidate was clean afterwards. Exact build
and cache-output logs are in `quillen-r1-newpin-direct-build.log` and
`quillen-r1-newpin-cache-setup.log`.

The complete scoped verification is still in progress here, not yet a receipt. No external CI,
review, merge, or publication claim is made. Earlier 4.37 receipts retain only their historical
base-specific meaning.

## Ownership/dependence rechecked

At the same new-prep milestone #63040 remains open at the original `54d9c065…` head, upstream main
still has no Quillen module, and #59133 remains open. Smith was not started or used. The most recent
`programme` transport timeout is separately logged; no PR, issue, comment or history deletion was
used to bypass it.
