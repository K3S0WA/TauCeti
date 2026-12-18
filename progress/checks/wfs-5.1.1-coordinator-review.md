# WFS §5.1.1: coordinator acceptance record

Checked 2026-12-18T16:16Z; completed verification recorded below at 2026-12-18T16:26Z.

## Position and clauses

- Roadmap `ModelCategoryTheory`, Part `WeakFactorizationSystems`, one target §5.1.1, one definition clause.
- Current upstream `main`: `7c1dc625ec854d7320fc94edbe033635cfcdffe3`.
- Canonical source commits: structure `7006cc7316`; identity-left construction `b3538f4bfe`.
- The named source theorem `isAccessibleWFS_iff_exists_algebraicWFS` belongs to later §5.2.3, not this target or the next §5.1.2. Do not substitute it.
- Suggested.lean also suggests `AlgebraicWFS.IsAccessible` for §5.2.1. Its definition is included here, but the accessibility equivalence is not claimed.

## Accepted source and independent replay

Run `smxt5zg93` used exactly two `moonshotai/kimi-k3.1-pro` members, 200 steps and 360 minutes; both accepted directions ended solved.

1. `awfs-structure`, m1: `Algebraic.lean`, SHA256 `8457f04a9eaaecad8f8c52b922dd513e0bc065390a715e3a1da3019c07cfb262`. Coordinator replay at 16:07:52Z compiled the accepted dependency and exact candidate, the ordinary-import `Checks/Algebraic.lean`, exact primary-source comparison, and 44 external axiom reports. All imports are ordinary public imports; no back-import is used. Every report uses only `propext`, `Classical.choice`, `Quot.sound`.
2. `awfs-identity-and-accessibility`, m2: `AlgebraicIdentity.lean`, SHA256 `6096345b2acfcb3532ba1a56c058f6f3c1d0d512c7f0dfedd5b50a064cda6ae1`. Coordinator rebuilt the six reused canonical dependencies and m1's byte-equal structure, then the exact identity source, ordinary-import checks `c9e1f5a6a4c6248d12e9f435fe13146d8802c9373376fba4f5d2105ff4e2b898`, and 39 external axiom reports. All use only the three permitted axioms. Logs `.scratch/wfs-5.1.1-identity-{source,import,axiom}-replay.log`.

The raw structure matches the primary Suggested.lean after removal of docstrings only: 16 fields in order `fact`, `δ`, `μ`, three counit/coassoc equations, three unit/assoc equations, `Δ`, `Δ_left`, `Δ_right`, `Δ_point`, `Δ_copoint`, `Δ_μ`, `Δ_δ`. In particular `Δ : fact.rFun ⋙ fact.lFun ⟶ fact.lFun ⋙ fact.rFun`, its left coordinate is the right coordinate of `δ`, and its right coordinate is the left coordinate of `μ`. `IsAccessible` is exactly `IsLocallyPresentable.{w} C ∧ A.fact.Z.IsAccessible.{w}`; no WFS instance, cardinal or endpoint condition was added.

The actual existing `isomorphismsTopFactorizationData` has `Z := Arrow.leftFunc`, `i := 𝟙 _` and `p := f`. The new AWFS supplies that fact, three explicit natural transformations and every raw law. Its accessibility uses the existing accessibility of the actual middle-source functor under `[IsLocallyPresentable.{w} C]`. The concrete nonidentity `AccessibleWFSChecks.boolUnitArrow : Bool ⟶ PUnit` has source Bool, identity first factor, original second factor, explicit point/copoint/δ/μ/Δ coordinates, two evaluated second-factor values, and an `IsAccessible.{0}` theorem.

Q1: source-exact typed replacements, checked above. Q2: ordinary imports and 44+39 permitted axiom reports checked. Q3: no added hypothesis; accessibility retains exactly its source-required local-presentability premise. Q4: arbitrary `w,v,u`; only the concrete example uses Type 0. Q5: names are dot-notation first/second/class/accessibility forms; named construction, structured factorization and Bool witness are public. External audit commands were not placed in library files.

## Current-main and live-work check

Fresh exact-name and subject open-PR searches found no competing Tau Ceti implementation. TauCetiRoadmap draft PR #6357 discusses moving seven Layer 5 targets into a new AWFS roadmap, says no implementation work exists, and is unresolved. Reading its actual review comments was material: finding F04/R01 recommends restoring/retaining the seven original WFS targets to avoid a supplier cycle. It is not an accepted specification change or a competing implementation. No GitHub escalation was initiated for this programme.

## Integration and remaining gate

Both candidate files are byte-identical to the accepted member sources, and canonical targeted module build passed. The isolated current-main dependency closure contains precisely eight TauCeti modules and 1,762 added lines. Coordinator scoped verify job `jmxt6sbqi` tests detached `8731dec3d457d3c34945c170d5f71ad0750a8ae9`, base `7c1dc625ec854d7320fc94edbe033635cfcdffe3`; all eight files were compared byte-for-byte against canonical sources. The first verifier passed caches/build/test but failed `simpNF` on fifteen concrete `[simp]`
attributes. That receipt and lint log are preserved as `wfs-5.1.1-lint-failed-*`. Correction
`21fc491f55` removes only those attributes; all computation declarations, proofs, ordinary
consumer uses and 39 original axiom reports remain, with final identity source SHA256
`1763a65c89c45d9ebbc2a736aa97f24bb36af58f14e3a02b2352733fc2cf3721`.

The final eight-file/1747-line verify head is `168e8d0bf2ef237962d09d5b64c6bfb8b09bb87c`, at
base `7c1dc625ec854d7320fc94edbe033635cfcdffe3`. The archived
[receipt](wfs-5.1.1-receipt.json) `168e8d0bf2ef-20261218T161918-i9s37ba_` has ok/complete true
and dirty false: all six steps PASS, build 51s/test 40s/lint 200s, eight byte-identical sources,
313 declarations, zero axiom violations and 73,928 module-system declarations. This is local
scoped verification, not an external CI claim. Exact [log](wfs-5.1.1-verify.log) is archived.

The next construction target is actually WFS §5.1.2, run `smxt6wc3t`, exactly two Kimi/200 steps/360 minutes. It defines retract classes of comonad coalgebra and monad algebra maps, their named realized factorization, their WFS and identity-left/Bool witnesses. It must not import or assume unavailable §3.3.2.
