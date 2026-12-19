# Statement and definition checks

Updated: 2026-12-18T15:54:31+00:00

Independent interpretation run `smxresaiq` produced the two reports below without access to the
roadmap text. Both members explained all nine supplied declaration groups in ordinary mathematical
language. The coordinator compared them with the roadmap and `Suggested.lean`: every hypothesis,
inclusion direction, universe and quantifier/witness scope agrees. WFS §2.1.2 is intentionally more
general (only `HasSmallObjectArgument`); MC §4.2.1 intentionally drops smallness of `I` and does not
identify accessibility with smallness. No statement correction was required. Both reports were
accepted and the run ended solved.

- [Independent interpretation A](statement-interpretation-A.md)
- [Independent interpretation B](statement-interpretation-B.md)

## MC §4.2.1 public API repair — 2026-12-17T12:23:06+00:00

Independent run `smxriyozq` checked only the new `SolutionSetConditionAt.of` introducer and
`exists_solutionSet` eliminator. Reports [A](api-interpretation-A.md) and
[B](api-interpretation-B.md) agree with the original definition: no global selector and no new
uniformity, uniqueness, or naturality. Both reports were accepted. A separate downstream file also
compiled with no `import all` using both declarations and printed only the allowed axioms.

## Smith blocked-route evidence

`smith-m1-final-check.log` and `smith-m2-final-check.log` are the final pinned Lean outputs from
the two unaccepted Smith drafts. They expose the remaining `isPushoutChainMapSucc` and
`chain_step_comm` failures. They are evidence for the blocked status, not proofs or checks that
passed. The compiler-generated warnings in these recovery logs were not reviewed as deliverable
code because neither Smith file was admitted to `TauCeti/`.

## Smith and coproduct statement checks

`smith-interpretation-B.md` is the first accepted independent interpretation for Stage 2's Smith
batch. It preserves the exact hypotheses/inclusions/existentials, confirms that coproduct
stability is constructed rather than added, and distinguishes the five class formulas
of the named model structure from the exact shorter corollary. `smith-interpretation-A.md` is the second. Both match the exact source scope and all class formulas; run `smxrnn0eo` ended solved.

## Endofunctor and equifier closure statement checks

Independent run `smxs083oh` produced [interpretation A](endofunctor-closure-interpretation-A.md)
and [interpretation B](endofunctor-closure-interpretation-B.md). Both were accepted after coordinator
comparison with the actual pinned Mathlib sources and the two candidate modules. They confirm the
four factorization maps and all sixteen component formulas, the real range decomposition, repleteness,
one-sided `F`-colimit/`G`-limit preservation, and the exact `(co)cone` and shape-instance premises.
Direction B also supplied ordinary thin-category countermodels for preserving the relevant colimit or
limit, the universal property, diagramwise membership, and source membership. The Bool identity-
endofunctor model shows the algebra premise is non-vacuous and necessary.

The run is a semantic audit, not a build or proof-status receipt. Its only source wording issue was
calling the singleton Bool-to-`PUnit` range subtype "nontrivial"; that phrase was removed before the
WFS target commit. Anonymous examples and specialized overlap with Mathlib's small-object second
factor/pointed endofunctor were recorded as qualifications, not duplicate general declarations.

Scoped verifier `jmxs11g9o` subsequently printed ALL LOCAL CHECKS PASS. Its complete
[receipt](endofunctor-equifier-receipt.json) is archived here: 14 changed modules and 358 checked
declarations, zero axiom violations, with build, test, lint, module-system and local-source checks
passing at the project pins. This is proof/build verification, separate from the semantic audit.

## AL §5.1.1 inserter-equivalence statement checks

Independent run `smxs26714` ended solved after acceptance of the
[literal interpretation](inserter-equivalence-interpretation-A.md) and the
[adversarial interpretation](inserter-equivalence-interpretation-B.md). The literal report inventories
all 46 declarations and the exact named functor, natural-isomorphism and equivalence data. The
adversarial report reconstructs both ordinary equivalences, confirms the two required coalgebra
symmetries and strict over-base conditions, and verifies the derivation of the other triangle by
`Equivalence.unit_inverse_comp` rather than a hidden premise. Both honestly distinguish semantic
analysis from compilation and execution.

Coordinator checks separately reproduced fresh pinned compilation, canonical module build, ordinary
downstream imports, Boolean-negation round trips, signatures and restricted axioms. The target commit
is `457d9a78c75780938bbf0854deb9d58b532e7e60`.

## AL §5.1.2 algebra-equifier statement checks

Independent run `smxs2f6tv` ended solved after acceptance of the
[literal interpretation](algebra-equifier-interpretation-A.md) and the
[adversarial interpretation](algebra-equifier-interpretation-B.md). The literal report checks raw
laws, genuine equifying transformations, full categorical equivalence data and all public APIs.
The adversarial report independently reconstructs the naturality and coalgebra orientations and
validates ordinary Q3 models: constant-true associative/nonunital identity-monad data, a unital but
nonassociative conjunction-writer algebra, and both dualizations through `Typeᵒᵖ`. Structural and
optional preservation necessity items are explicitly declined. Source-level Q3 declarations remain
explicitly deferred; no such compiled tests are claimed. The target commit is
`e0f632789d0d880ba4a1551c3b8cbca2278201ea`.

## AL §5.1 combined PR-sized verification

The first whole-programme attempt retained all 17 accumulated target modules. Build, tests and 758
axiom checks passed, but its 4,251 added lines exceeded the 3,000-line PR cap, so it was rejected and
never counted as passing. The failed receipt is preserved on `wip`.

The corrected isolated candidate contains only the three AL §5.1 source files and their actual
`Presentable/Equifier.lean` dependency, exactly as committed on
`programme`, on current main `b31dc62b2a489c8c1f7904e3002eea3556927c88`. The four source files are
1,584 lines. The complete [receipt](al-5.1-verification-receipt.json) reports **ALL LOCAL CHECKS
PASS**: precheck, caches, 95-second build, 39-second test, 175-second lint, module-system and
local-sources; 418 declarations across four modules have zero axiom violations. A repeated
`git diff --exit-code` over the four paths established exact source identity. This is PR-sized
scoped verification, not a whole-programme-cap bypass, external CI or reviewer approval.

## WFS §3.1.2 realization checks

The two independent interpretations are [literal](realization-interpretation-A.md) and
[adversarial](realization-interpretation-B.md); run `smxs55p56` ended solved. They confirm GKR's
retract-class WFS iff both exact-object one-law structures, and the corrected arbitrary-class iff
`IsWFS L R ↔ leftRetracts = L ∧ rightRetracts = R ∧ both conditions`. Class uniqueness follows from
the retract argument. The broader `IsWFS L R ↔ both conditions` is explicitly rejected: identity-left
with enclosing `top/top` has identity cloven structures everywhere, but `Empty ⟶ Bool` has no
self-lift. The separate realized `(isomorphisms, all maps)` example is genuine and non-vacuous.

Compilation is separated from semantic review. The focused three-module
[build](realization-focused-build.log) succeeds, and seven principal axiom reports use only the
allowed three axioms. Scoped [lint](realization-lint-pass.log) passes with 0 new dot-notation errors.
The independent scoped [test log](realization-test-partial.log) checks 220 declarations in these
three modules with zero axiom violations.

There is **no passing complete verifier receipt**. Current upstream `3777c6a468` lacks valid
module-system artifacts for unrelated modules, initially 133 and then 163 after further tests.
Repeated bounded foreground whole-library builds timed out before all those artifacts completed,
and disk exhaustion interrupted one build-output tool call. Only the main checkout's generated
`TauCeti` cache was removed (48 GB); all proof sources and the isolated verifier artifacts remain.
The representative missing upstream module compiled successfully in 114s. Consequently the target
is proved and statement checked, and these focused checks pass, but the broad build/module-system
gate still needs an uninterrupted completed run. It is not marked verified or externally reviewed.

## WFS §3.2.1 accessible weak factorization systems

The [literal interpretation](accessible-wfs-interpretation-A.md) and
[adversarial interpretation](accessible-wfs-interpretation-B.md) independently confirm the exact
`IsLocallyPresentable ∧ WFS ∧ ∃ F, F.Z.IsAccessible` target, all introduction/elimination APIs,
identity-left factorization, and `(isomorphisms, top)` WFS. They distinguish the actual
`Arrow.leftFunc` source projection from an identity endofunctor on arrows. The pseudo-generalization
from WFS/accessibility to local presentability or to universal accessibility is rejected, with the
discrete two-object counterexample, and top/top is separately not a WFS on types.

Two implementation candidates were accepted. One initially had unused-binder lint; it was returned
and passed after its `_hp` correction and replay. The first reviewers initially requested named
non-vacuity data; exposed `AccessibleWFSChecks.boolUnitArrow` and `boolUnitFactorization` now supply
a named ordinary factorization, with `isomorphismsTopFactorizationData`, `isWeakFactorizationSystem`,
middle `Bool`, identity first factor, original second factor, both class proofs and `fac`. The named
Type 0 accessible WFS theorem is checked too. Nine focused example-data axiom reports, all sixteen
original API reports and the one-file milestone checks use only the permitted axioms. Non-vacuity is
encoded in the direct explicit data, not by an arbitrary choice witness.

Final target commit: `38c25f72eb97dbea96bec167904127cbfce38f76`. Upstream
`29f3df25f8ea30b06c34d3f8eeb97136f1b83b55` was merged as `acb70d630f`; pinned Mathlib cache had
9,211 files already decompressed, while Tau Ceti artifacts required 31 downloads/two lookups and
were verified incremental. The complete [receipt](wfs-3.2.1-receipt.json) records **ALL LOCAL
CHECKS PASS**: precheck, both caches, build (42s), test (38s) and lint (186s). One changed module
has 29 compiled declarations with zero axiom violations; all 73,802 modules opt into the module
system and scoped local-sources pass. The isolated file equals the target exactly, and 47 GiB
remains free. This is current-main scoped local verification, not external CI or reviewer approval.

## GeometricTopology Roadmap B source and ownership audit

The [source/overlap audit](roadmap-b-change.md) records the refreshed roadmap and upstream pins,
initial live PR/Intention searches, report corrections and final 144-row queue reconciliation.
The [Layer 1 inventory](geometrictopology-layer1-inventory.md) and
[Layer 3 inventory](geometrictopology-layer3-inventory.md) preserve every statement, source line,
complete `Needs:` line, implementation location and dependency/readiness state in the requested
section order. `QUEUE.md` carries the same split with live-owner status rather than requiring a
section-level "one statement per section" interpretation.

The Layer 3 planning report was accepted after a correction: it has 63 source-audited rows. The
Layer 1 report was rejected for bundling the three dimension-one cases and could not be revised
because its model budget was spent. The coordinator added those three rows and checked the two
existing sphere identities directly, giving 81 Layer 1 rows. It is not presented as an accepted
second independent interpretation. Final queue totals are 64 taken, 39 source-ready and 41 waiting;
draft PR #55888's refreshed `on-hold` status changes the collar-interior row from source-ready to
`taken by others`. Intention #285's administrative hold remains binding within its scope.

These are source and programme-planning records only, not Lean build results, proof certificates,
or independent semantic acceptance of all 144 statements. Unique-ID, field, reference and table
checks pass; every target still needs its own fresh upstream/PR/Intention audit and exact Lean
statement verification before implementation or submission.

## WFS §3.2.2 proof-start checks

[Search receipt](wfs-3.2.2-start-search.json): current upstream `29f3df25f8` has no target
`IsAccessibleWFS`/`isAccessibleWFS_of_isSmall`, and all four fresh exact-name/accessible-WFS PR and
Intention searches returned zero with `incomplete_results:false`. Proof run `smxsvad41` started with
2 Kimi members at 200 steps/360 minutes after the GeometricTopology programme checkpoint was pushed.
This is a launch/conflict check only, not a proof or verification receipt.

## WFS §3.2.2 accessible small weak factorization systems

The [receipt](wfs-3.2.2-receipt.json) records a complete, clean scoped verifier result:
`ok:true`, `complete:true`, `dirty:false`, upstream base `29f3df25f8` and five-file isolated head
`89e0ec11fbd1`. The final output printed **ALL LOCAL CHECKS PASS** in job `jmxsw8rau`: build 49s,
test 39s, lint 195s, 147 declarations with zero axiom violations, all 73,806 modules opted into the
module system and local-sources passing. Both caches were refreshed. The exact
[verify log](wfs-3.2.2-verify.log) is retained, not just the process exit status.

The [coordinator review](wfs-3.2.2-coordinator-review.md) documents replay, source identity and
verification scope. The direct [named-factorization proof review](wfs-3.2.2-direct-proof.md) and
[existential proof review](wfs-3.2.2-existential-proof.md) were both independently checked. Their
ordinary downstream results are [direct](wfs-3.2.2-direct-downstream.log) and
[existential](wfs-3.2.2-existential-checks.log), with the full target signature and only
`propext`, `Classical.choice`, `Quot.sound`. The accepted canonical source is commit
`8f44e190c0f9faadd9671750092aea361e933cc4`, and its ordinary-import public
empty-to-singleton Type-w corollary is checked.

The [failed full-history precheck](wfs-3.2.2-precheck-failed.log) and its
[receipt](wfs-3.2.2-precheck-failed-receipt.json) remain recorded separately. It is not a passing
receipt or a failed proof: 72 programme files were outside TauCeti/. The final verifier instead has
exactly the five necessary direct modules because four accepted dependencies were missing upstream.
No external CI or upstream review result is implied by this local scoped pass.

## WFS §3.2.3 start: products and slices

[Launch checks](wfs-3.2.3-start-search.json): zero current matching open PRs/Intentions, with
`incomplete_results:false`. Latest upstream is `ee9a02b7a0`, and its merge `f8b1ffed43` into
`programme` contains no target `IsAccessibleWFS` declaration. Product, Over and Under targets are
tracked separately in `QUEUE.md`. Run `smxt082sn` explicitly uses 2 Kimi members at 200 steps and
360 minutes: small products versus Over/Under slices. This launch/check audit is not a proof or
verification receipt.

## WFS §3.2.3 accepted candidates and passing scoped verification

Both directions of run `smxt082sn` were independently replayed and accepted, ending solved with
solutions for products and Over/Under. The [coordinator review](wfs-3.2.3-coordinator-review.md)
checks the exact source scope, all three accessibility clauses, actual middle functors, ordinary
imports, Fin-2/Type-w and Bool computations, and allowed axiom lists. The product replay verified
37 new/changed declarations; the slice replay verified 54 public declarations. All use only
`propext`, `Classical.choice`, `Quot.sound`.

Canonical commits are `c25443068d` (`Arrow.pi`), `3a3fa44785` (accessible products) and
`eb5193577e` (accessible slices). Product [replay](wfs-3.2.3-product-replay.log) and
[audit](wfs-3.2.3-product-audit.log), and slice [replay](wfs-3.2.3-slice-replay.log),
[ordinary-import downstream](wfs-3.2.3-slice-downstream.log) and
[axioms](wfs-3.2.3-slice-axioms.log) are the coordinator's actual outputs, not copied claims from
member notices. Initial scoped `jmxt1dwhb` passed build/test but failed lint on one product simp
attribute and three unused slice private instances; its explicit [failed log](wfs-3.2.3-lint-failed.log)
and [receipt](wfs-3.2.3-lint-failed-receipt.json) are preserved. Corrections `096efd2236` and
`23cef5fa17` retained the public mathematical statements and replayed all ordinary examples and
axiom checks. Retry `jmxt1olkb` also failed lint on two analogous base-C premises; its
[second failed log](wfs-3.2.3-lint2-failed.log) and
[receipt](wfs-3.2.3-lint2-failed-receipt.json) are distinct evidence, not successful receipts.
Final correction `80fa17bb75` was independently replayed, then `jmxt1xpt5` printed
**ALL LOCAL CHECKS PASS**. The [validated receipt](wfs-3.2.3-receipt.json) records clean
`ok:true`, `complete:true`, `dirty:false`, head `3228a0bca6`, base `ee9a02b7a0`, nine
byte-identical direct-dependency files, build 42s, test 40s, lint 198s, 323 declarations and zero
axiom violations. [Actual output](wfs-3.2.3-verify.log) is retained. Current upstream
`7c1dc625ec` was merged as `f229309a65` with no relevant mathematical file change. No external
CI or review approval is claimed.

## WFS §3.3.1 cloven-map proof start

Exact open searches for `WeakFactorizationSystems`, `cloven` and `Clov` returned zero and are saved
in [the launch record](wfs-3.3.1-start-search.json); source-wide upstream search also has no Clov
declaration. Run `smxt1cf07` explicitly uses 2 `moonshotai/kimi-k3.1-pro` members, 200 steps and
360 minutes. Directions are `cloven-coalgebra-api` and `cloven-constructors-equifiers`, consuming
the existing `Realization`, pointed/co-pointed, inserter and equifier APIs. The required concrete
checks include an identity left-cloven object, exclusion of the nonidentity Bool-to-PUnit map on
the left, and right-cloven structure on that same map without incorrectly requiring its section.
These are source/conflict audit and launched work only, not accepted definitions or proofs.

## WFS §3.3.1 cloven categories: accepted/replayed and verified

The [coordinator review](wfs-3.3.1-coordinator-review.md) compares the exact coalgebra/algebra
categories, all four cloven formulas, naturality/`homMk`, strict forgetful fields and lift API to
the original definition. It records the one accepted full candidate, the second direction's
budget-limited documentation rejection, and independent compilation of its helpers rather than
counting two accepted candidates. Generic inverses, Bool identity, nonidentity left exclusion,
right identity retraction and computed lift were genuinely replayed.

Canonical sources are `2fe94331ff` and `fbdf21debe`; the latter removes redundant forwarding
aliases to the already existing AL equifier/inserter APIs, not cloven content. The scoped
[receipt](wfs-3.3.1-receipt.json) for `jmxt2cihy` validates `ok:true`, `complete:true`,
`dirty:false`, head `3e89094435`, base `ee9a02b7a0`, and exactly ten exact-source files
(2,404 additions). [Actual output](wfs-3.3.1-verify.log) has **ALL LOCAL CHECKS PASS**: build 44s,
test 39s, lint 184s, 452 declarations and zero axiom violations, module-system all 73,931. Source
identity was rechecked after the result. The prior 13-module/3,948-line optional forwarding
closure was inspected but not rerun as a known cap failure; no oversized proof scope was hidden.

## WFS §3.3.3 cloven composition start

WFS §3.3.2 remains waiting on its full AccessibleLimits prerequisites. §3.3.3 needs only §3.3.1.
The [start audit](wfs-3.3.3-start-search.json) shows zero current WFS/cloven/Clov matches, with
`incomplete_results:false`; unrelated Lemma 2.12 PR titles were not mistaken for this target.
Latest upstream `7c1dc625ec` is merged as `f229309a65`, and the refreshed roadmap statement is
unchanged. The original [GKR Lemma 2.12](https://arxiv.org/html/1802.09889v1) supplies the explicit
lift square: top map `sectionMap A ≫ F.Z.map φ`, with its right triangle and natural-factor
identities giving exactly the required ClovL compatibility.

Run `smxt2g3g0` has 2 `moonshotai/kimi-k3.1-pro` members at 200 steps/360 minutes, one proving
left composition/(1,g) compatibility and the other dual right composition/(f,1) compatibility.
Both require actual named construction, exact morphism formulas and ordinary-import concrete
checks. No candidate has yet been accepted, and no passing §3.3.3 receipt is claimed.

## WFS §3.3.3 both cloven composition halves verified

The [coordinator review](wfs-3.3.3-coordinator-review.md) records independently compiled proofs
and classifications of (1,g) and the correct dual (f,1), including initial prompt-orientation
correction rather than forcing the candidate to a guessed dual theorem. The left receipt
`b10300b109b6-20261218T143818-2dc02b8p` has 489 declarations/0 violations (build 51s/test
39s/lint 190s); the right receipt `2226cd73c6b1-20261218T145247-_7_474mb` has 494 (47/39/188).
Both reports independently confirm `ok:true`, `complete:true`, `dirty:false`, source identity,
and all six steps passing. The target's two genuine dependent-source scopes remain separately
verified. Earlier hash-command, namespace and three-left/two-right concrete simp failures are
preserved in the respective failed logs, not promoted as passing checks.

## WFS §4.1.1 both lifted-class directions verified

The [coordinator review](wfs-4.1.1-coordinator-review.md) checks the exact left
`L.inverseImage V.rlp.llp = L.inverseImage V` and right
`R.inverseImage U.llp.rlp = R.inverseImage U` identities and exact-pair WFS consequences.
`Adjunction.llp_map` and `rlp_strictMap` are genuinely consumed. Independent ordinary examples
reproduce exposed factorization, positive/negative membership and the corresponding WFS at
identity adjunctions instead of inferring class statements through an enclosing class. No
accessibility or cardinal premise was moved into these results.

The [passing receipt](wfs-4.1.1-receipt.json) covers nine exact modules/1,487 added lines with
185 declarations/0 violations, build 50s/test 41s/lint 191s and module-system 73,929. Actual
head `12eb15a75e` and base `7c1dc625ec` are validated, with all six passing stages. The two
failed docstring-position build receipts are retained separately; the complete standard header
was replayed before success. No external CI or review result is claimed.

## WFS §4.2.4 mapped-generator right-lifted WFS verified

The [coordinator review](wfs-4.2.4-coordinator-review.md) checks the exact identity
`I.rlp.inverseImage U = (I.map F).rlp`, ordered pair equality, named SOA factorization, and
both mapped-generated and right-lifted WFS statements. `rlp_isoClosure` and `Adjunction.rlp_map`
use actual strictImage/isoClosure helper proofs. SOA consumes smallness of strictMap under
`I.IsSmall`; `ofLE` changes only membership while computed middle/functors remain the named
small-object ones. No unjustified `IsSmall (I.map F)` or alternate enclosing property is used.

The source-required M local-presentability premise is retained despite SOA using C. The verifier
initially failed on the corresponding unused-argument lint, preserved in
`wfs-4.2.4-lint-failed-receipt.json`; the correction names `_hM` and documents that retention,
rather than deleting or fabricating a use. The final
[passing receipt](wfs-4.2.4-receipt.json) at `8e77c468ec` has seven exact files with build 43s,
test 39s, lint 200s, 163 declarations with zero violations, all six steps clean and module-system
73,926. Actual output and byte identity after success are archived. The wider sets-to-groups check
remains deliberately deferred.

## WFS §5.1.1 AlgebraicWFS start

The fresh [claim audit](wfs-5.1.1-start-search.json) finds no open `AlgebraicWFS`, algebraic
weak factorization or `Lfun`-distributive-law match. Current upstream lacks these declarations.
Run `smxt5zg93` explicitly uses two `moonshotai/kimi-k3.1-pro` members at 200 steps/360 minutes:
`awfs-structure` and `awfs-identity-and-accessibility`.

The work must supply the complete structure with the sixteen fields from Suggested.lean:
actual fact, δ, μ, comultiplication/multiplication and all three unit/associativity laws on each
side plus Δ and its six left/right/point/copoint/multiplication/comultiplication compatibility
laws. `AlgebraicWFS.IsAccessible` is separately exactly local presentability of C and accessible
actual A.fact.Z, with no hidden cardinal or endpoint premise. One member handles the raw structure
data and projections; the other supplies the identity-left named AWFS and accessibility with real
computations on Bool→PUnit. No arbitrary-F identity-transform shortcut or placeholder field is
admitted. No candidate has been submitted yet; this is only the proof-start audit and limits
record, not a theorem or verification pass.

## Recognition round 2 repair and verification

The [review record](recognition-round2-review.md) distinguishes the canonical proof/import/existence
repairs from eight legacy findings against immutable listed branches. The current generic WFS
constructor assumes exactly `HasFactorization T.rlp.llp T.rlp`; the earlier Stage 1 statement audit
above referred to its older `HasSmallObjectArgument` form and is retained as a historical record,
not the current declaration's hypothesis. Smith's private existence statement now carries its
promised trivial-fibration conclusion. No separate independent mathematical interpretation was
run for these changes, so this is not an additional claim of independent statement checking.

The complete [receipt](recognition-round2-verify-receipt.json) and
[verifier log](recognition-round2-verify.log) certify the isolated source
`f62b7ea33356b7c3ace8ce84f9d10fed72ab8c8c` against `1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`.
All nine actual dependency modules, totalling 1,974 additions, match programme source commit
`d1c2aaf52b9ba9ee5063c2a9afe0e5001f330b6c` by full-path equality. All six steps pass; 248
declarations have zero axiom violations. These are local scoped checks, not external CI or review.

## Model Categories §1.1.1 and §1.1.4 proof start

The [live launch audit](mc-layer1-start-search.json) records own-claim #7256, the unchanged upstream
head, exact-name/open-PR queries, and two subsequent API rate-limit errors separately. It does not
turn those errors into zero matches. Intention #285's administrative hold excludes its collar and
boundary-gluing track from target selection despite the old inventory's `ready` labels.

Run `smxthn80f` has exactly two `moonshotai/kimi-k3.1-pro` members at 200 steps/360 minutes:
§1.1.1 Brown factorization plus both derivability clauses, and §1.1.4 unrestricted localization
saturation. Both directions are registered. This is a start record only: no candidate, statement
check, accepted proof or verifier receipt exists for these two new targets yet.

## MC §1.1.1 Brown and §1.1.4 localization saturation

The two new targets were both accepted in `smxthn80f` after coordinator proof replay and exact
source/signature/axiom checks, and independently audited in `smxtipvxa`. Their mathematical
interpretations are [Brown](mc-1.1.1-interpretation.md) and
[localization](mc-1.1.4-interpretation.md). Coordinator reviews are
[Brown](mc-1.1.1-coordinator-review.md) and [localization](mc-1.1.4-coordinator-review.md).

Brown's [complete receipt](mc-1.1.1-receipt.json) records one direct module/144 additions,
all six stages passing and four declarations with zero axiom violations at isolated head
`4c66091853b2` against base `1d6a8ac64b`. Its first singleton-source scoped lint failure over the
retained `W_E` assumptions is preserved in the three `mc-1.1.1-lint-failed-*` artifacts. The corrected
Brown derivability lemmas retain the original binder types under underscore-prefixed instances,
rather than erasing data or disabling lint. Semantic review finds all four source statements and
both Derives clauses faithful and flags the exact identity/source-structural `declined` analysis.

Localization's [complete receipt](mc-1.1.4-receipt.json) records one direct module/169 additions,
all six stages and nine compiled declarations with zero violations at `91af3e77aa8f` against the
same base. Its theorem is for arbitrary f and arbitrary localizer, with no final bifibrancy premise.
The independent semantic review finds no mathematical gap, but leaves Q5 **declined** for the 54-line
main proof and deliberately keeps rate-limit uncertainty separate from empty search results.
Neither the semantic run nor these two separate one-file receipts constitutes external CI.

## MC §1.1.2 proof start

The [fresh launch audit](mc-1.1.2-start-search.json) records unchanged upstream, own Intention
#7256, no live model-category worker lease, and three completed exact-name open-PR zero searches.
Run `smxtjc31z` has exactly two Kimi/200-step/360-minute members implementing left/cofibrant and
right/fibrant derived existence, objectwise characterization and absolute postcomposition. The
left source signatures and right unit/composition direction are fixed explicitly. No acceptance,
statement check or complete receipt has yet been claimed for this new target.

## MC §1.1.2 derived-functor existence, characterization and absoluteness

The [coordinator review](mc-1.1.2-coordinator-review.md) records one repeated-proof repair on each
side. The right candidate was returned and accepted after consolidation into one private Brown
derivability helper. The left candidate compiled but exhausted its member budget after the same
review finding, and the coordinator performed the corresponding proof-preserving consolidation;
it is not labelled an accepted second swarm solution. All three exact Suggested left results and
all three genuine right duals are retained, with actual total existence and correct composition
unitor/counit directions.

Independent fidelity reports are [left](mc-1.1.2-interpretation-left.md) and
[right](mc-1.1.2-interpretation-right.md), both accepted in correctly configured `smxtk7f5c`.
They find no semantic discrepancy, explicitly distinguish source review from compilation and
preserve Q2/Q3 limitations and corrected scratch failures. The earlier default-sized semantic
launch was stopped before any result was used. Archived reports have only trailing Markdown
whitespace normalized; original reports remain in the member area.

The [four-file receipt](mc-1.1.2-receipt.json), [verifier log](mc-1.1.2-verify.log) and
[canonical replay](mc-1.1.2-replay.log) prove the exact Brown/LeftDerived/Quillen/RightDerived
scope, 779 additions, on upstream `1d6a8ac64b...` at isolated head `72c3f5662cc7...`. All six steps
pass, with 64 declarations and zero axiom violations. This includes both real dependencies absent
upstream, not a falsely singled-out leaf module. These are local scoped checks, not external CI.

## MC §1.1.3 total-derived composition proof start

The [launch search](mc-1.1.3-start-search.json) and [direct upstream path audit](mc-1.1.3-upstream-path-audit.json)
record current upstream `7a603b651c9a...`, no current ModelCategory directory there, unchanged
relevant dependency/toolchain blobs, own claim #7256, no area worker lease and complete zero
searches for total-derived-composition work. The raw 300-file-capped compare is retained in analysis
scratch and explicitly not treated as an exhaustive tree read.

Run `smxtl5fsq` is the sole proof run used for this target: two Kimi members, 200 steps/360 minutes,
on left and supporting right composite-derived pairs. Each source functor must preserve both
co/fibrant objects and restricted trivial maps. Public composite natural transformations must have
correct component computations and canonical-total corollaries. No accepted candidate or scoped
receipt exists yet for this new target; preserve its exact source hypotheses rather than forcing
stronger Quillen data to reuse convenient earlier statements.

## MC §1.1.3 composition and WFS component audit

For composition see the [coordinator review](mc-1.1.3-coordinator-review.md),
[receipt](mc-1.1.3-receipt.json), and [canonical replay](mc-1.1.3-replay.log).
The generic and canonical total-left-derived-composition theorem, right supporting generalization,
public unit/counit formulas and original generic cofibrant/fibrant object hypotheses were all
independently replayed. The scoped artifact has three real dependency modules and 535 additions,
17 checked declarations, zero axiom violations, all six stages passing at `24ed7de55e42...`.
An earlier generated redundant simplification rule was removed without changing any theorem.
The [failed receipt](mc-1.1.3-lint-failed-receipt.json) and [failed lint log](mc-1.1.3-lint-failed.log)
show the distinct initial 18-declaration/536-line lint finding. A stale guard subsequently expected
536 and was corrected to the actual 535 before any new verification, not reinterpreted as a Lean failure.
There is currently no full Github CI/PR evidence or new independent semantics audit for this target.

For WFS, see [component audit](wfs-5.1.3-source-audit.md),
[consumer check](wfs-5.1.3-counit-consumer.log), and [recovery checkpoint](wfs-5.1.3-recovery-checkpoint.md).
Those prove five elementary counit/delta/mu component facts, not the full double-category theorem. All
other counit/projection work, general coherence, strict double categories and forgetful strict functors
remain subject to independent complete proof and validation. The inherited coalgebra postfix failed on
its current pinned sources, with raw logs `wfs-5.1.3-coordinator-check-01.log` through `-04.log`.
It was not promoted into canonical `TauCeti/`.
