# GT1.3.1.02 Direction B — coordinator repair and delivery review

The first B candidate `e14f7cd8142a09bea5acabfa3088a0915bcd3f54` passed independent replay, the
12,124-job build and consumer, and native checking (40 declarations, zero violations), but was
rejected because the central approximation spanned 90 declaration lines. m2's later run exhausted
before submitting a repair and left an uncommitted split in its worktree. A's independent direct
candidate was likewise rejected for 76/130/61-line declarations and could not continue after its
model budget was spent. See `gt-1.3.1.02-b-first-q5-rejection.md` and
`gt-1.3.1.02-a-first-q5-rejection.md`.

The coordinator tested m2's unfinished repair rather than discarding it. The split protected
approximation, local value bound, global-Morse step and support-controlled extension preserve the
public statement and mathematical construction. Fresh replay, the **12,124-job** build and consumer
all pass; official native checking passes **45 declarations, zero violations** after the new helper
declarations are included. Independent Q5 audit found all 33 `Existence.lean` declarations at most
**48 lines**, and all eight `Interior.lean` declarations at most 15 lines. Commit
`fa7de6dd90371dcb0b26cc6a5452951f24a5df99` preserves the repair on `al/excellent-triad`.

A fresh detached verifier at that exact commit passed all six stages: cache-mathlib 6s,
cache-tauceti 12s, build 143s, test 48s, lint 341s. Receipt
`fa7de6dd9037-20261222T055948-r_duutl3` is `ok=true`, `complete=true`, `dirty=false`, names exactly
`Morse.Interior` and `Morse.Triad.Existence`, and records 79,695 module opt-ins. This is complete
local verification, not external CI. Final tree is `432e0461e8df4cf156a2d45b360f358e3a2b0f61`.
Patch SHA-256 is `c576c94b6ea64c9a4abca562c2e255bbdabf926dc76bea4c9ef9c6feefa5f9c2`, and
index-only reconstruction reproduced that tree. The validated Q1–Q5 PR description SHA-256 is
`ca0adb85ee20552cfd9bd2caf740b135ce4d73471c3ccf6642bc8f9e3064909e`.

Before allocating the next target, all 12 final target artifact parts were preserved and only the
rebuildable full-build tree was removed, restoring 68 GiB from 13 GiB. Evidence:
`gt-1.3.1.02-b-post-receipt-cleanup.log`. No push, PR, issue, comment, external CI or
`SUBMISSIONS.md` entry was made.
