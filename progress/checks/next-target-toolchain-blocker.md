# Next-target pin blocker — 2026-12-20

Both accepted AL §2.1.3 routes and all coordinator checks are complete: m1 has a complete local
six-stage receipt `f551c70c98bd-20261220T225343-nt2a1ms3`; m2 has separately replayed named-module,
ordinary-import and 20-declaration private-artifact checks. No AL proof run or verifier process is
now running. No further target branch has been allocated.

## Refresh and exact blocker

The fresh universal-property duplicate check found no corresponding universal property in current
Tau Ceti `TauCeti/CategoryTheory/Inserter/Limits.lean` or pinned Mathlib inserter files. Current
public searches returned no relevant universal-property PR and no inserter Intention. The roadmap
text of AccessibleLimits §2.1.6 is unchanged and still genuinely open. However, after both accepted
AL proofs were complete, upstream advanced:

- Previous accepted base: `c56d11703a4ecee25d7a6158511799381da786a6`.
- Newly fetched upstream `tauceti/main`: `234714a1a489a8e5fb9e014c0882eb7973da31ee`, 99 new commits.
- Required new toolchain: **`leanprover/lean4:v4.38.0-rc2`**.
- Required new Mathlib: **`3b556f815b813d7d43e156c4ffc2c07abb413ce0`**.
- Private installation currently contains only **`leanprover--lean4---v4.38.0-rc1`**.
- Previous matching progamme Mathlib was `59eeb892afd065d2c2235b764388c2ea2f47e00b`.

The updated upstream changed geometry files, not `TauCeti/CategoryTheory/Inserter/Limits.lean`
or the target statement. That does not remove the requirement to verify new code at its actual pin;
old-pin acceptance is not silently reusable as current-main verification. No branch or target was
started using a mismatched toolchain, and no installs or deletions have been made by this assessment.
The connected fork remains at the older synchronized `c56d11703a` from the last fetch, exactly
matching the previously verified upstream at that time—there is no claim that it includes these 99
new commits after the upstream advance.

## Resource condition and proposal for approval

`df -h` reports about 25 GiB free, below the usual 50–55 GiB Tau Ceti private-cache requirement.
Two compiled old-pin worktree `.lake` trees remain protected against source deletion: one about
66 GiB and one about 63 GiB. Any requested cache installation should be preceded by preserving all
unpublished branches/commits/worktrees/source records and cleaning only explicitly permitted
rebuildable outputs. In particular, the completed bounded-ball source commits and receipt documents
remain immutable; the target `.olean`/`.olean.private`/`.olean.server` parts can be preserved before
clearing remaining generated output. `repo-wip` and all actual source contents remain untargeted.

**Awaiting explicit approval before** installing the exact current `4.38.0-rc2`/Mathlib `3b556f8…`
privately and cleaning the corresponding generated old-pin outputs. This approval is not assumed
from the earlier `4.38.0-rc1` setup or from file-fork synchronization. On approval, the next honest
target is AccessibleLimits §2.1.6's inserter universal property, followed by a new matching-pin
verification. §2.1.6 remains source-ready, but is not marked in progress until those prerequisites
are actually addressed.

The publication issue is separate: all four requested fork-push retries failed with exact
`github_unavailable` errors after the synchronization check, and public refs remained 404 or
`c70e5c16…`; see `publication-fork-sync/`. No hidden new publication or CI result is implied here.

## Resolution — 2026-12-21

Luuk explicitly authorized installation of the current upstream pin and the old-pin output cleanup
through 2027-01-06, including subsequent upstream pin moves. I first verified a complete bundle
of all **29 local heads** (not 28 as the initial manual count stated) and copied all six target
`.ilean`, `.ir`, `.ir.sig`, `.olean`, `.olean.private` and `.olean.server` parts. Two guards failed
before any deletion: the manual head count and then a mistaken ref/SHA sort normalization. Once
those were corrected, the bundle's complete normalized inventory matched. Only
`../verify-gt-bounded-bicollar/.lake/build` was removed. Every source branch/worktree remains.
See `bounded-ball-cleanup-preservation.json` and `bounded-ball-cleanup-authorized.log`.

The authorized setup finished as background job `jmxx17h18`, exit 0. The exact wrapper environment
reports Lean `4.38.0-rc2` and checkout `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
The current new universal-property worktrees are at upstream `158368fae0` on that pin. Disk after
setup is about 60 GiB. No stale rc1 path is being used. Full log:
`rc2-universal-setup.log`.
