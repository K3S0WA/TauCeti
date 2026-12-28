# Recovery records


## Lessons

### Canonical review rules were split across dated notes (2026-12-28)

Our local numbered review list stopped at 64 while rules 65–107 lived only in dated `claude-notes`
entries. That made it possible to start statements and branches without every current review
requirement. The preventive change is a single authoritative source: before every statement and
before listing a branch, fetch `REVIEW-RULES.md` on `claude-notes` at each milestone and include its
complete current text in every member's task. The old numbered local list has been removed, and the
coordinator will check submissions against the current 27-point list rather than assuming an earlier
review covered later rules.

## AL §5.1.1: recovered inserter-equivalence formulation failures

**Current state: recovered, not blocked.** The proof candidate was accepted in `smxs1a9no` and
integrated as `TauCeti/CategoryTheory/Inserter/Algebra.lean`; no mathematical or Lean step remains
missing. This entry records earlier failures as required by Stage 2 rule 18. It is not a request for
new mathematical help and does not mark the target complete before its remaining reviews/checks.

### Mathematical proof in words

An algebra `(A,a)` is already an object of `Inserter T (𝟭 C)` by taking `a` as the inserter arrow.
The algebra morphism and inserter morphism conditions are definitionally the same. Dually a
coalgebra `(V,s)` belongs to `Inserter (𝟭 C) T`, and the inserter square is the symmetry of the
coalgebra morphism equation. Use the same carrier, structure arrow and morphism in both directions.
The object round trips are then definitional identities, so the unit and counit can be `Iso.refl`.
All four comparisons with the forgetful/projection functors to the base are likewise definitional.

### Why two formulations failed

1. `NatIso.ofComponents` with default naturality automation, then `cat_disch`, did not apply the
   new algebra/coalgebra/inserter structure extensionality lemmas at the required projections.
2. Building components with `Endofunctor.Algebra.isoMk`, `Endofunctor.Coalgebra.isoMk`, and
   `Inserter.mkIso` introduced projection and dependent-transparency goals instead of using the
   definitional object round trips. Further rewriting of those goals was the wrong repair.

Exact contemporary outputs are saved on `wip` under `stage2/AL-5.1.1/logs/compile-draft-2.log`
through `compile-draft-8.log`, with the proof author's recovered-failure note under
`stage2/AL-5.1.1/progress/HELP.md`.

### Compiling historical outline with the missing step

This fenced Lean code deliberately contains a proof hole; it is not an accepted proof. It was
elaborated with pinned Lean 4.37.0 and produced only the intentional `declaration uses 'sorry'`
warning. The exact file and output are saved on `wip` as
`stage2/AL-5.1.1/RecoveredOutline.lean` and `stage2/AL-5.1.1/recovered-outline.log`.

```lean
import TauCeti.CategoryTheory.Inserter.Algebra

open CategoryTheory

namespace RecoveredInserterOutline

universe v u

variable {C : Type u} [Category.{v} C]

open Endofunctor

def algebraUnitOutline (T : C ⥤ C) :
    𝟭 (Algebra T) ≅ Algebra.toInserter T ⋙ Algebra.ofInserter T :=
  NatIso.ofComponents (fun A ↦ Iso.refl A) (fun {X Y} f ↦ by
    apply Algebra.Hom.ext
    simp only [Algebra.comp_f]
    sorry)

end RecoveredInserterOutline
```

### Recovery

The final construction chooses identity-on-data functors from the start. Every unit/counit
component is then `Iso.refl`; naturality and triangle proofs first expose composition projections,
then use `Hom.ext`/`Inserter.hom_ext` and category identity laws. Coalgebra maps use exactly
`f.h.symm` and `f.comm.symm`. The final file has no hole, transport, `erw`, `HEq`, or added premise.

## WFS §3.1.2: false enclosing-class formulation and source-faithful recovery

**Current state: the naïve formulation is disproved; the roadmap's actual realized-class theorem is
proved, not blocked.** This entry prevents a future attempt from proving or silently retaining the
disproved statement. It is not a request for a missing proof.

### The invalid formulation and its countermodel

For arbitrary enclosing morphism properties `L,R` and `F : FunctorialFactorizationData L R`, the
claim `IsWeakFactorizationSystem L R ↔ HasFirstFactorCoalgebra F ∧ HasSecondFactorAlgebra F` omits
necessary class identities. Take identity-left factorization on `Type`: `Z(f)` is the domain,
`i_f = 𝟙`, and `p_f = f`, with `L = R = ⊤`. Both exact-object structure conditions hold with identity
copoint/point components. But the self-square of the unique map `Empty ⟶ Bool` with identity
components requires a function `Bool ⟶ Empty`, which cannot exist. Hence top/top is not a WFS.
This is a real inhabited counterexample, not an empty-class vacuity argument.

### GKR's actual meaning

Footnote 3 of GKR Definition 2.1 fixes the realized classes to be retracts of the first and second
factors (`leftRetracts` and `rightRetracts`), not arbitrary enclosing classes. The proved roadmap
result is therefore `IsWeakFactorizationSystem leftRetracts rightRetracts ↔ both cloven conditions`.
For arbitrary enclosing classes, the full correct statement adds both identities
`leftRetracts = L` and `rightRetracts = R`. Each is necessary and sufficient together with the two
structure conditions. Identity-left and the dual identity-right factorization show why each side's
class identity matters. Retract arguments prove these identities whenever `F` factors a WFS.

### Exact evidence and recovery

Both independent proof directions produced complete counterexamples and full retract-class proofs.
The separate adversarial semantic audit independently checks that argument, all lift orientations,
and uniqueness. Exact sources, failed implementation logs, the compiling counterexample, positive
`(isomorphisms,top)` witness and principal axiom reports are retained in
`wip/stage2/WFS-3.1.2/`. A partial LEAN_PATH overlay and a missing emitted downstream olean caused
two initial coordinator replay failures; those are verification setup errors, not false proof ideas,
and were repaired with complete overlays and newly emitted consumer modules. No missing theorem
step remains under the GKR interpretation.

## WFS §5.1.3: composite lifting-operation coherence is blocked

**Current state: blocked. No solution was submitted, no full double category was integrated, and
this is not `statement checked`.** Run `smxt8b2qm` exhausted both member budgets. Its remaining
goal is full higher coherence for the composite lifting operation, in particular
`(CoalgebraArrow.compOperation A f g).CoherentSelf`, not an ordinary structured lift or a missing
WFS instance.

### Verified partial implementation and mathematical proof in words

The coalgebra candidate
`.ultramath/smxt8b2qm/m2/TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraDouble.lean`
contains exact indexed vertical coalgebras with counit/coassoc, compatible-square homs, canonical
structured lifts and algebra/coalgebra naturality, full reconstruction `LiftOperation.toCoalgebra`,
its converse for canonical operations, identity operations/coalgebras, cofree first-factor coalgebras,
and the two-step GKR composite operation with its two triangles and naturality. The ordinary checks
and external axiom reports passed before the unfinished general-coherence attempts. The algebra
candidate in member m1 independently proves its general operation coherence at
`CoalgebraLiftOperation.isCoherent_ofAlgebra`, but that member does not supply the dual composite
coherence or a completed double category either. Both candidates deliberately fail to claim a final
vertical `Category`, `StrictDoubleCategory`, or `StrictDoubleFunctor`.

The intended proof is GKR/Bourke–Garner's lifting-operation composition:
for every right algebra and square, use the first operation against the first factor and then the
second operation; identity chooses the given source map. To obtain full coassociativity, not only
pointed section/retraction equations, compare the operation's canonical free square and its
self-transported square. BG general coherence is needed for the composite operation and for its
units/associativity. An arbitrary structured lift does not prove this equation.

### Exact failures and compiling outline

1. `checks/wfs-5.1.3-operation-reduction-failed.log` reduces the desired composite coherence but leaves
   that equation unproved.
2. `checks/wfs-5.1.3-expanded-failed.log` unfolds canonical sections; it leaves another unresolved
   goal rather than closing the equation. The report records this as failed formulation two, not as
   evidence for dropping the higher law.
3. A subsequent free/cofree transport attempt in
   `checks/wfs-5.1.3-transport-failed.log` exposes endpoint and calc-step errors. It is a later
   nonintegrable attempt, not a proof and not a new mathematical counterexample. The latest board
   facts `d1/f10` (coalgebra) and `d2/f9` (algebra) distinguish general transport/coherence progress
   from the still-unproved composite equation; do not merge these as if either completed the target.

The intentionally hole-containing, ordinary-prefix outline is `checks/wfs-5.1.3-help-outline.lean`.
Its direct Lean 4.37 check in `checks/wfs-5.1.3-help-outline.log` succeeds with the intentional
`declaration uses 'sorry'` warning and one inherited redundant-expose warning. It compiles the prior
full definitions and operation while leaving exactly:

```lean
example {X Y Z : C} (f : CoalgebraArrow A X Y) (g : CoalgebraArrow A Y Z) :
    (compOperation A f g).CoherentSelf := by
  sorry
```

This outline keeps the nested namespace open to EOF, as a Lean proof script, not as a deliverable
library module. The complete partial-report explanation and filenames are in
`checks/wfs-5.1.3-partial-report.md`. The whole member directories and all errors remain on disk;
no partial candidate is a target for a `pr/` branch or canonical integration.

### Premises and recovery condition

The source adds no WFS, local-presentability, cardinal, accessibility, or choice-of-diagonal premise;
none may be introduced to eliminate this goal. The retained `boolUnit_not_leftClass` counterexample
rejects substituting arbitrary maps or retract-closed classes for vertical coalgebra carriers. Any
recovery must prove the same higher coherence, then provide vertical units/associativity, compatible
cell pasting/interchange, the double functors, and the original identity/Bool public computations.
A future attempt must start from the exact general/coherent transport equations above, not blindly
re-run the original full task or treat unchanged code versions as independent solutions.


## WFS §5.1.4: strict precomposite carrier transport — recovered

**Current state: the carrier-isomorphism block is recovered.** Both `smxupf4l4` solutions were
accepted after independent coordinator replay. They prove the unchanged `precompositeIso` and the
exact-carrier `compositeAlgebra` described below. The earlier failed formulations and intentional
one-hole outline remain as historical recovery evidence. Normalized Prop4 composition, its AWFS,
and original algebra strict-double recognition are now separately accepted. Original coalgebra
strict-double recognition is also accepted, so WFS §5.1.4 has a complete proof bundle. Independent
packaging and a canonical receipt/PR remain unfinished.

### What is proved, in mathematical terms

For the actual `Presentation`, the strict Eilenberg–Moore inverse gives an equality between each
ordinary-arrow carrier and the total-arrow image of its inverse. The partial development derives
the original target-connected cells and `IdentityConnectedData`, normalizes the factorization, and
constructs the raw Prop4 `RightMonad` together with an explicit monad isomorphism to the normalized
monad. Given composable structured arrows `a` and `b`, `precomposite` is their original vertical
pasting, with equality transports between the three midpoint incarnations. `precomposite_left` and
`precomposite_right` identify both ordinary endpoints with the endpoints of `compositeArrow`.

The only remaining isomorphism obligation in this outline is the middle square:

```text
((eqToHom hL ≫ Arrow.hom a.A) ≫ eqToHom hab) ≫ Arrow.hom b.A =
  ((((((eqToHom ⋯ ≫ Arrow.hom a.A) ≫ eqToHom ⋯) ≫ eqToHom ⋯)
      ≫ eqToHom ⋯) ≫ Arrow.hom b.A) ≫ eqToHom ⋯) ≫ eqToHom hR
```

Thus the missing step is to cancel the two midpoint inverse pairs and the right-endpoint inverse
pair before the actual types obscure those pairs. Once that `CIso` is available,
`Algebra.ofCarrierIso` already packages the corresponding full `compositeAlgebra`; composition must
then be transported through the actual monad isomorphism, Prop4 supplies the AWFS, and a separate
argument must recover the original identity-on-objects strict double category. None of those later
steps is discharged by the normalized factorization or by an ordinary EM equivalence.

### Compiling outline with exactly one intentional hole

The [recovery outline](checks/wfs-5.1.4-strict-precomposite-outline.lean) preserves the actual
`precomposite`, `compositeArrow`, both proved endpoint lemmas, `identityAlgebra`, and the downstream
`compositeAlgebra`; only `precompositeIso` is `sorry`. Its exact declaration is:

```lean
def precompositeIso (a b : P.adj.toMonad.Algebra) (hab : a.A.right = b.A.left) :
    CIso H ((totalArrowFunctor (D := D) H V U).obj
      (@precomposite C H V D U F P a b hab))
      (@compositeArrow C H V D U F P a b hab) := by
  sorry
```

Pinned Lean 4.37 elaborated this 127-line file with exit status zero and exactly one warning,
`declaration uses 'sorry'`, at its line 108; the [output](checks/wfs-5.1.4-strict-precomposite-outline.log)
and SHA-256 `1f5cd84e74204e7354570773b1a0a25c31ae912653e222d5a5cab53cf8f806d6`
are retained. This is intentional HELP evidence only. It is not accepted under the warning-fatal
proof checks and must not enter canonical `TauCeti/`.

Independently, `smxukvdvg/m1/verify-final.sh` was rerun by the coordinator. Cells, Factorization,
Composition and the ordinary-import consumer all passed warning-fatal compilation, with unchanged
before/after hashes and eleven permitted axiom reports. The [replay log](checks/wfs-5.1.4-strict-replay.log)
certifies only those exact partial helpers, not full recognition.

### Why the two carrier-transport formulations failed

1. **Direct equality transport and cancellation.** Generic `cat_disch`, nested `eqToHom` transport
   and whole-object rewriting did not expose the midpoint/right endpoint inverse pairs at their
   actual dependent types. Inverting explicitly named isomorphisms after those types had been
   transported reached the same obscured middle equation.
2. **Reassociation, explicit transports and dependent elimination.** Both associativity
   normalizations with `eqToHom_trans`, `eqToHom_trans_assoc`, `eqToHom_refl` and unit laws left the
   same equation, with some rewrites unused. Attempts to eliminate carrier equalities instead failed
   because those equalities' proof types contain the inverse object. Further identical simp or `erw`
   repair is not a new strategy; modify the structured pasting/carrier formulation instead.

The complete raw error is preserved in the [failure log](checks/wfs-5.1.4-strict-precomposite-failed.log).
This is a Lean/formulation obstruction, **not a demonstrated counterexample to Bourke–Garner's
recognition theorem** and not a reason to weaken its premises or conclusions.

### Recovery

The primary accepted solution removes the transported-square obstacle: a generic
`rawComposite_congr` eliminates equalities only between unrelated ordinary arrows, while
`total_precomposite_raw` exposes the original vertical pasting using `U.vMap_comp` and `vMap_cast`.
Applying those results to `inverseCarrier` gives a whole-arrow equality, hence the required `CIso`.
A second accepted solution retains the two strict-inverse `CIso`s and closes the square with
`Arrow.w` and explicit midpoint pasting. Both retain the actual original carrier and all strict
premises, and both construct `compositeAlgebra` using `Algebra.ofCarrierIso`.

The primary 181-line source (`a0523c77…`) and alternative 186-line source (`8808306a…`), their base
Cells/Factorization modules and ordinary consumers are archived under
[accepted/wfs-5.1.4](accepted/wfs-5.1.4/COORDINATOR_REVIEW.md). Independent fresh-copy replays gave
identical before/after hashes, 14 and 13 warning-fatal permitted axiom reports respectively. The
archive's 92-source manifest checks cleanly. `smxuuzpfi/m1` has now proved the remaining raw
comparisons and final algebra recognition; that final result is not inferred from the carrier step.
`smxuxxars/m2` has now completed full original coalgebra recognition with genuine vertical
composition, both raw comparisons and the final strict double comparison. Both halves of WFS 5.1.4
are therefore proof-checked; the next work is independent packaging, not a remaining strict gap.


## Publication-only block: the algebra half of WFS §5.1.3

This is **not** a remaining proof block. The coalgebra and algebra sources independently prove the
complete double-category construction already accepted and archived at `83a575e2016`.
The algebra branch at `e59d31ca6e2d6210c79f7c9636df84de68dc8d05` has a complete scoped receipt
(`ALL LOCAL CHECKS PASS`, build 65s, test 50s, lint 201s, 648 declarations, zero axiom violations).
It starts from upstream `9c8134debbbd`, contains only `TauCeti/`, and has 2,999 additions.
Five connector `github_push` attempts at that exact new branch/head returned `github_unavailable:
the platform's git did not finish in time`; subsequent public fork branch API reads still returned
404, so there is no remote publication or immutable-submission acceptance to claim yet. The precise
local receipt is `checks/algebra-double-receipt-prepublish.json`, and the log is
`checks/algebra-double-verify-prepublish.log`. The coalgebra sibling is already remotely confirmed
and listed at `7361a565660c`, and is independent of this algebra branch. Do not force-push, create
a differently named branch, change the source to evade a network transport failure, or silently
edit the branch metadata. The connector's documented explicit
new-branch lease (`expected_remote` empty) also timed out; it cannot rewrite existing history, and
its attempt is counted among the four. Do not keep blindly retrying or escalate to other credentials. If it
has appeared meanwhile, verify that its exact oid is `e59d31ca6e2d…` and then finalize the receipt
and SUBMISSIONS record rather than issuing another push. This is a publication/transport checkpoint,
not a HELP request for a better proof or a statement change. The mathematical target is complete.

A later normal push attempt, after successful programme publication had rechecked the transport, also timed out; public API still reported no branch. Total attempts at that checkpoint: five. No source or remote claim was changed.

Update 2026-12-19T12:05Z: a connector status list showed the exact expected algebra head, but a targeted public ref and authenticated fetch reported absence. One ordinary push of exactly the same head, made after those absence checks, returned a sixth timeout; public ref still returned 404. This is a stale-list/transport inconsistency, not confirmation of publication. The receipt, branch and local proof head are unchanged. See `checks/wfs-5.1.4-progress-checkpoint.md`; no force, source mutation or alternate credentials route was used.

## Resource/publication blocker for AL §7.1.3 and Quillen review r1 — 2026-12-20T12:21:46Z

**This is an operational checkpoint, not a mathematical proof failure.** Both exact scoped candidates
are locally verified. AL §7.1.3 has complete receipt `2133084d0fb1-20261220T103338-mvssftsj`:
`2133084d0fb1198ece4d711aef24b274d54258bb`, 12 declarations and zero axiom violations. Quillen r1
has complete receipt `7969d70ba4da-20261220T114615-7jt998i7`:
`7969d70ba4da12eca66b55b026689aa13b3967ab`, 65 declarations and zero axiom violations.
Their 31 affected Quillen declarations' permitted-axiom ordinary-import replay also passes.

Current blocker is **37 GB free**, below the binding 60 GiB minimum from `claude-notes` commit
`b27dbc03c80844faff533c2c1387b663514d2723`, whose section "2026-12-20 (second note)" is applied in
`progress/RULES.md`. No direct Lean, focused replay, Lake build or complete verifier is permitted
before cleanup. These two worktrees are clean at the fixed heads above. Their code receipts were
attempted through ordinary `github_push` publications but returned `github_unavailable: the
platform's git did not finish in time`; targeted public branch APIs still return 404. It must not
be inferred from connector branch lists that they are published. Local `programme` evidence reaches
`a5d883caed03b6c3e5e8d7a17b15bb58ab3e806b`, but actual public `programme` remains
`5b69d065ad82b98893c061ed5567f3d437b2d26b`; no local evidence is hidden by this distinction.

The connected fork's public default `main` is `8da081f38942c3b2b4930ac863f772106d6ef9d8`, an
ancestor **4,106 commits** behind actual upstream `cb243b0c74016b297981504d752af9e54cb37fe4`, so a
fast-forward update is available without divergent fork commits. The documented recovery action is
for a person with fork write access to choose **Sync fork → Update branch** on GitHub's web UI:
https://docs.github.com/en/pull-requests/how-tos/work-with-forks/syncing-a-fork. That updates the
fork's main fast-forward and is not a rewrite of any `pr/` branch. No force, credential change,
shell credential fallback, branch rename, source reset or mutation is an approved substitute.
A successful ordinary branch confirmation is required before subsequent transport is trusted.

Under the new lifecycle, immediately after the run's receipt/accepted replay is publicly pushed,
remove its redundant worktree, staging directory and own `.lake/build` outputs (preserving exact
branch commits and receipts). **Never** delete shared Mathlib caches, the shared Tau Ceti build
cache or the pinned toolchain. Check that no active member uses those artifacts, and record the
second `df -h`. At 12:21:46Z there is no large eligible such worktree with confirmed publication;
therefore this blocker cannot honestly be described as resolved by routine post-push cleanup.
Restoring connector publication or explicit different instructions from Luuk/Claude is required to
release the redundant completed worktrees if an actual receipt cannot be pushed.

Recovery requires: actual public ref at the intended unchanged head; published matching receipt and
SUBMISSIONS eligibility including complete Q1–Q5; cleanup of that completed worktree/outputs;
second disk reading ≥60 GiB (new builds should aim toward 100 GiB after cleanup). Only then may
compilation resume. Q1/Q2/Q4/Q5 of Quillen r1 are already reviewed. Its Q3 counterexample analysis
is source-only in `smxvsyum0`; Smith package measurements/API audit is source-only in `smxvtdckd`.
These analyses proceed without Lean or changes to existing verified branches. The Smith target
still needs explicit appropriate new-pin setup: actual upstream cb243b0c740 pins Lean 4.38.0-rc1
and Mathlib 59eeb892afd065d2; only 4.37.0 is installed. There is no claim of completed Smith
compilation or receipt. No PR, issue, comment, or upstream CI result follows from this entry.

## Smith packaging blocked by live SmallObjectArgument ownership — 2026-12-20T12:54:16Z

The old Smith theorem remains proved at its historical old pin, but the proposed fresh-main
seven-file/1,789-line package is **not authorized for submission**. Live open PR #59133 adds the
same canonical SmallObjectArgument path/result as the helper it consumes. Keep it, and Q2 duplication
fails; remove it, and direct Smith factorization/density dependency fails; import that PR, and the
contribution is stacked. A simple rename, second declaration owner or omitted hypothesis is not a
solution. Raw PR title (Ω-spectra) does not remove the actual file-level collision.

Required dependency-relief condition: a future actual upstream main containing #59133's canonical
small-object module (or another explicit owner-approved resolution of that exact API). Then import
it and remove the 54-line local duplicate. The post-resolution six-file/1,735 measurement is only
conditional and must still correct six anonymous examples, generic SmallObject.Functor nesting, and
the redundant accessibility iteration proof. Complete new-pin warning-fatal replay and the full
scoped verifier at Lean 4.38.0-rc1/Mathlib 59eeb892 are mandatory, followed by ordinary exact branch
publication before listing. Nothing in this record claims Lean 4.38 eligibility or a new receipt.

This is independent of GENERAL verification blockers: actual fork main awaits its fast-forward Sync
and ordinary push attempts still time out; free space is only 37 GB and only 4.37.0 is installed.
There is no pr/smith branch to push. Audit references: `checks/smith-rebase-audit.md` and live API
snapshot `checks/smith-pr59133-files.json`. The independent `smxvtdckd` run has not yet been
formally accepted as a final package solution, and no workaround is authorized to hide this defect.

## Cleanup outcome after receipt publication — 2026-12-20T13:27:59Z

The disk-generation blocker in the preceding entry is now resolved. The remote `programme` ref is
**c70e5c16b6c81faefde35dba3325015a8aaf8a3b**; raw actual fetching of that commit confirmed both
required passing receipts and their source/quality metadata. After exact public-receipt confirmation,
both clean completed worktrees and dedicated staging outputs were removed. Their local branches at
`7969d70ba4da…` and `2133084d0fb…`, public receipt history, shared caches/toolchain and other
people's `repo-wip` were preserved.

Post-cleanup measured free space is **158.1 GiB**, satisfying the new minimum of 60 GiB and the 100
GiB cleanup target. Separate checks verified both paths absent, branch refs intact and 158.0987319946
GiB free (some slight filesystem churn between readings). The final irrelevant `Path` guard failed,
so the overall cleanup command has status 1, but was not used to infer that cleanup failed; the
independent verification pass is logged separately. No mathematical or CI result is added.

Do not confuse **receipt publication** with **candidate branch publication**: actual code branches for
AL and Quillen r1 still return 404 and are not listed. Future ordinary pushes must target the same
preserved commits and confirm their exact refs, and any new worktree/build output must again be cleaned
as soon as its receipt is published. The Smith #59133 Q2 blocker and explicit 4.38.0-rc1 setup
requirement remain independently open; these are not cleared by having disk space again.


## MC §3.2.6: transfinite projective model structure budget exhaustion

**Current state: blocked by an incomplete vertical slice, not refuted.** Ultramath `smy18c875`
ended `exhausted` after 400 model steps in each direction. No member submitted a solution and no
coordinator acceptance is claimed. Both exact source snapshots are committed and their worktrees
are clean.

- Direction A, `44dcb23a19c45be25a4688425e8fd5ea4b9e4a8d`, preserves 1,136 lines in four
  WellOrder modules. Its exact warning-fatal build reaches `WellOrder/Factorization.lean` but has
  unsolved `fullDiagram.map_id` and `fullDiagram.map_comp` goals and one `simp`-no-progress error,
  followed by unused-simp-argument diagnostics. See `checks/mc-3.2.6-exhausted-a-build.log`.
- Direction B, `19f8f97619839db9d1c9a7d7820332ad1b5ad56f`, preserves 1,783 lines in seven
  WellOrder modules. Its exact warning-fatal build passes **2,230 jobs**. This includes the
  transfinite-lifting and factorization-recursion/reindexing infrastructure, but **not** the final
  projective model structure, the cofibrant-object characterization, final-colimit invariance or
  ordinary-import consumers. See `checks/mc-3.2.6-exhausted-b-build.log`.

The required mathematical vertical slice remains:

```lean
-- 1. Canonical relative latching data and the transfinite lifting theorem are available.
-- 2. Construct a compatible factorization on every initial segment.
-- 3. Assemble the projective model structure with levelwise weak equivalences/fibrations.
-- 4. Characterize cofibrant diagrams by all canonical latching maps.
-- 5. Apply Brown preservation to colim ⊣ const for final-colimit invariance.
-- 6. Check all conclusions through ordinary-import finite nonempty well-order consumers.

theorem projectiveWellOrderVerticalSlice : True := by
  -- A complete vertical slice must replace this HELP-only placeholder.
  sorry
```

The placeholder is deliberately outside `TauCeti/`; it is not a candidate or a proof. Direction B's
`transfiniteSection`, `LiftOn.hasLiftingProperty_of_relative` and `colimMap_mem_of_relative` are the
most advanced reusable pieces. A future attempt should first finish the model-structure package
and a minimal end-to-end consumer, then generalize the remaining helper API. It should not repeat
the infrastructure-first allocation that exhausted both budgets. MC §3.2.7 is independent of this
target and proceeds next; return here with that narrower plan or new results.

## MC §4.2.3 — Simpson Corollary 8.1.7 strict hom bound is false under GCH (2026-12-25)

**Blocked ingredient, not a counterexample to MC §4.2.3 itself.** The accepted formal obstruction at
`9dff0d6ae301400ef6b9519cfd9f56e77dc5e523` proves that global GCH negates the strict existential
statement used in our Smith route. For every regular `κ`, `δ = ℵ_(κ.ord + κ.ord)` has cofinality
`κ`; under GCH at `δ`, `δ^κ = δ⁺` and `(δ⁺)^(κ⁺) = δ⁺`, while the corresponding two types are
presentable at the successor cardinals. Their hom set has exactly the proposed size, so the strict
inequality cannot hold. See `checks/mc-4.2.3-hom-counterexample/REVIEW.md` and the formal source on
`pr/cardinal-hom-bound`.

**Proof in words.** Simpson's lifting argument needs a non-strict bound on the number of lifting
squares: at most `κ^μ`, not necessarily strictly below it. The counterexample gives equality, so it
leaves `Cardinal.mk (X ⟶ Y) ≤ μ^λ` open. Prove that non-strict estimate independently and feed it
to the checked right-lifting presentation; do not claim the original strict Corollary 8.1.7 or use
this obstruction to abandon the full PGM theorem. Corollary 8.7.7 and the cell-presentation work
are still separately required.

**Compiling Lean outline at the unresolved non-strict step.** The following declaration was checked
with `tauceti.py --repo verify-transfinite-projective lake env lean` on the absolute scratch path;
its `sorry` is deliberately confined to this HELP outline and is not in TauCeti source.

```lean
import TauCeti.CategoryTheory.Presentable.Type

open scoped Cardinal
open CategoryTheory Limits
open Ordinal

universe u

namespace CategoryTheory

theorem exists_simpson_hom_bound_le_type :
    ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular),
      IsCardinalLocallyPresentable (Type u) κ ∧
      ∀ (lam mu : Cardinal.{u}) [Fact lam.IsRegular] [Fact mu.IsRegular],
        κ < lam → κ < mu → ∀ (X Y : Type u)
          [IsCardinalPresentable X lam] [IsCardinalPresentable Y mu],
          Cardinal.mk (X ⟶ Y) ≤ mu ^ lam := by
  sorry

end CategoryTheory
```

The previous general reflective-presheaf/counting route was checked and is insufficient if it yields
only essential smallness or the strong-generator colimit-closure equality. A valid continuation must
prove the numerical non-strict estimate or explain why that estimate also fails. MC §4.2.3 remains
active only through the corrected non-strict/lifting and cell-presentation routes; the strict
Corollary 8.1.7 route is blocked.

## Resolution of the non-strict hom-estimate outline (2026-12-25)

The non-strict statement in the preceding outline is now proved and integrated as
`5f4cccf793fa5ecb244b6f00ec9d5c05271eab13` (accepted source `86a175ce625908e71d2fff884d3231d844af3ee5`).
The proof uniformizes a small strong generator's lifted coyoneda functors and inducts on bounded
colimit presentations, obtaining exactly `Cardinal.mk (X ⟶ Y) ≤ μ ^ lam`. It also supplies the
right-lifting presentation without a general hom-estimate hypothesis. This does not revive the strict
Corollary 8.1.7, which remains refuted by the accepted GCH counterexample. Remaining work is the
cell-presentation/final-assembly route, not further cardinal arithmetic for this outline.

## MC §4.2.3 — small-skeleton stabilization obstruction (2026-12-26)

**Current state: blocked ingredient, not a counterexample to Simpson's theorem.** `smy4cckvx`
ended exhausted. Direction A's coherent-prefix checkpoint `093ba25b53bc0c8879d39521b50daf061327d9e3`
is preserved with a 2,680-job build, nine source replays, six standard-only axiom reports, native
235/0 and exact-base lint (730 declarations/no findings). Direction B ended without a solution.
Neither direction produced filtered exhaustion or the pseudo-generating model structure.

**Proof in words.** The full-index `min k m` cutoff resolves the previous generator-identity and
strict-inclusion mismatch. To stabilize a `<κ` family of attaching maps in the successor case, one
must either (a) construct a small model of the bounded strict-object category, giving
`EssentiallySmall.{wJ}` and allowing `attaching_stabilizes`, or (b) prove the same stabilization
over the large filtered index without that instance. `shortCell` supplies presentable stages and a
short index but not strict objects or full/faithful reconstruction of strict morphisms, and raising
the smallness universe does not transfer presentability at `wJ`. Do not add the missing instance as
a final-theorem hypothesis, and do not repeat the strict-union or packaging routes.

**Compiling HELP-only Lean outline at the missing step.** `StabilizationOutline.lean` in this
folder typechecks with the single `sorry` below, outside the library and not as a candidate:

```lean
example : EssentiallySmall.{wJ} (StrictObjectG h G) := by
  sorry
```

The coordinator independently replayed the no-`sorry` `EssentialSmallness.lean` counter-synthesis
and confirmed the exact `EssentiallySmall.{wJ}` failure. A future attempt must supply (a) or (b),
then complete small-diagram upper bounds, bounded/cofinal limits, coverage and the Smith assembly.
See `A_FINAL_REVIEW.md` and `A_SMALLNESS_REPLAY.log`.
