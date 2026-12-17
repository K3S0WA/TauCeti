# Stage 1 recovery state — 2026-12-17T10:53:23+00:00

## Current work

- `programme` is the main checkout; its verification/progress checkpoint is `dcd76e8bd5`.
- Smith run `smxrfwxxq` is active with 2 members, 400 steps/member and a 16-hour limit. Direction A is
  direct Beke; direction B is reuse-first/alternate. Members write only in `.ultramath/smxrfwxxq/`.
  Do not rebuild, merge or switch the main checkout during that run.
- This is `wip`; files under `stage1/` are recovery copies and nothing here counts as proved.

## Completed and checked batch

- WFS §1.1.1, MC §2.1.1, WFS §2.1.1 (local not for submission), WFS §2.1.2, and MC §4.2.1 are built
  and independently statement checked. Reports are copied in `stage1/checks/`.
- Their target commits are `108a7886ba`, `1c26d71c37`, `697f222a66`, `b0310efd73`, and `fef1ec7b03`.
  Follow-ups `d4040d3f16` and `801e46bcae` are also included in these recovery copies.
- Full scoped verifier `jmxrfkj0e` printed ALL LOCAL CHECKS PASS on the exact `TauCeti/` tree at
  `801e46bc`: precheck, caches, build, test and lint. Complete receipt:
  `7d2d391bb5d6-20261217T104246-ogci9svw/receipt.json` in the Tau Ceti verify cache.
- Earlier failures were only mixed-diff/shared-Lake setup issues. The final run used a sibling
  worktree with its own Lake output; that temporary worktree can be removed after backup.

## Next actions

1. Monitor `smxrfwxxq`; judge each submission by exact source fidelity, independent pinned
   elaboration, #print axioms and build/code-quality checks. Do not accept a plausible Smith argument
   with an unchecked J construction or modified small-object step.
2. If a route reports a gap, preserve the exact obstacle and complete helper lemmas here. After three
   seriously different attempts, mark Smith blocked and record why rather than weakening the theorem.
3. When Smith succeeds, integrate in a target-only commit, run a fresh statement-interpretation run,
   scoped verify, and update the final Stage 1 report. Then cancel all reminders and stop before
   Stage 2. The elementary MC §4.2.1 Q3 smallness item remains declined as documented.
