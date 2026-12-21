# Coordinator review — WeakFactorizationSystems §1.1.3, Direction B

## Result and exact candidate

Accepted locally on 2026-12-21 as a complete property-level proof and selected for delivery. Branch
`al/wfs-op-slices-products`, commit `fbd52a5b1a60bf84d6571cbe6da85fa931d99298`, base
`08f33bc6416fc0dd0d21d5d737bf199d45341239`, final tree
`89579f08d6cdb97791d38bb44188171b4a8fed4b`. Only
`TauCeti/CategoryTheory/MorphismProperty/WeakFactorizationSystem.lean` changed, +270/-2 (300 lines).
Source SHA-256 is `a1e28ff74869951f644dd2d85eb637fa09a421d8d1a7b45f5485d16065796cfb`;
consumer SHA-256 is `c559f44ca8f95f7b37d887f946d9ee68099c1635e719f71a5d0a8b1107ad9be0`.
The worktree was clean and the historical unmerged `Factorization.lean` was not used.

## Statement and proof audit

The candidate proves every component of README §1.1.3. The opposite instance has reversed classes;
`MapFactorizationData.op` and reversed lifting give its factorization/lifting obligations. Over and
Under use forgetful-created classes with explicit `MapFactorizationData.over/under` constructions
and valid slice triangles. The product instance takes two independent WFS inputs and uses
componentwise `MapFactorizationData.prod` and `HasLiftingProperty.prod`; it is not restricted to
`C × C`. The class-valued WFS conclusions are instances, matching the repository API rules.

`leftMaps` and `rightMaps` are exactly `ofHoms` of `data.i.app` and `data.p.app`.
`leftClass_eq_retracts` and `rightClass_eq_retracts` identify both WFS classes with those retract
closures using the actual lifting/retract argument. `wfs_unique` equips the same raw data with a
second WFS and proves both classes coincide. No model-category, smallness, accessibility or
local-presentability premise appears.

## Independent checks and complete receipt

At Lean 4.38.0-rc2/Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, a hash-pinned copied source
passed warning-fatal whole-file elaboration and copied-module compilation. The selected named build
passed **1840 jobs**. The ordinary public consumer imported the fresh coordinator artifact first on
`LEAN_PATH` and passed every induced WFS, arbitrary lifting/factorization uses, both retract
equalities and uniqueness. Seven principal axiom reports contain only
`propext`, `Classical.choice`, `Quot.sound`. The official native checker on fresh coordinator
artifacts passed **46 declarations, zero violations**. Evidence:
`wfs-1.1.3-b-coordinator-{replay,consumer,axioms,hashes}.log`.

The full verifier then passed all six stages: cache-mathlib 6s, cache-tauceti 11s, build 198s,
test 49s and lint 371s. Receipt `fbd52a5b1a60-20261221T181420-u09hr1lg`, archived as
`wfs-1.1.3-b-full-receipt.json`, has `ok=true`, `complete=true`, `dirty=false`, the exact
head/base/file and 46 declarations/zero violations. This is complete local verification, not
external CI or review.

Before that run, only the detached merge-replay output `../verify-programme-rc2/.lake/build` was
removed; the before/after record is `wfs-1.1.3-b-full-verify-cleanup.log`. Candidate source/builds
remained intact. Free disk was 106 GiB before the verifier and 51 GiB afterward.

A is retained only as a local alternative. The two candidates edit the same module and have
overlapping declarations, so future packaging uses B alone and does not stack them. The public
fork API returned 404 for B when the delivery package was prepared; no public branch, PR or
SUBMISSIONS entry is claimed.
