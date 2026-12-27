# WFS 3.3.2, right direction

## Exact artifact

- Worktree: `/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-al-isofibrations`
- Branch: `wfs/cloven-right-accessible`
- Base: `987aa4c88476e11c0d453331c1898c14f27192a0` (the committed parent).
- Head: `994ccd7a6b734fb66776bfa329c217dd59d7d3c0`.
- Only committed file: `TauCeti/CategoryTheory/MorphismProperty/ClovenRightAccessible.lean`,
  +206/-0, SHA-256 `c336b308fbca8a7c98bf94fe22dd60547e5c08a3a7a55abba2577f1e6fd76320`.
- External ordinary-import consumer: `RightConsumer.lean`, SHA-256
  `59e6cd2035d7de6450efa0577fd3b2746f5b8c06acd9394f80a256af15c77c4e`.
- `ClovenRightAccessible.lean` beside this report is a byte-identical source snapshot. The
  worktree is clean and its file equals the committed blob.

## Proof

For fixed `F` on locally presentable `C`, `F.rFun_isAccessible` and the pointed-algebra
accessibility theorem make `ClovR F` accessible. The wrapped pointed forgetful functor creates
small limits. Since `Arrow C` has them, so does `ClovR F`; accessible completeness then supplies
small colimits, and the existing accessibility cardinal is packaged with them to prove local
presentability. The forgetful functor is accessible and continuous, so the accessible
right-adjoint functor theorem makes it a right adjoint. Its isofibration instance is the existing
pointed-algebra instance.

For the strict image, `ClovR.retractSecondFactor A` has `i = F.point.app A.obj`, `r = A.str`, and
retract equation `A.unit`. Hence `A.obj.hom` is in `F.rightRetracts`, which equals `R` for a WFS.
Conversely, for `f` with `R f.hom`, the square with top `𝟙 f.left`, left `F.i.app f`, right
`f.hom`, and bottom `F.p.app f` commutes by `F.fac_app`. WFS lifting chooses a diagonal whose two
triangles are precisely the inputs of `ClovR.ofRetraction`. This constructs a cloven object on
the exact arrow `f`, without iso transport. Extensionality therefore gives
`ObjectProperty.ofObj (ClovR.forget F).obj = R.objectPropertyArrow`.
`IsAccessibleWFS.clovR_package` installs the three components of the accessible-WFS witness and
returns local presentability, right adjoint, isofibration, and this exact image equality.

The ordinary-import consumer checks the arbitrary-universe fixed-factorization package and the
chosen-factorization accessible-WFS package. On `Type 0` it uses the identity-left WFS and the
nonidentity `Bool → PUnit` arrow: it constructs the exact cloven object, proves strict-image
membership, and exhibits the second-factor retract. It also prints 20 principal axiom reports.

## Final checks on the exact clean head

- Changed-module `lake build --wfail`: **3,092 jobs, pass** (`final-named-build.log`).
- Changed-source `lean -DwarningAsError=true`: **pass** (`final-source-replay.log`).
- Scoped `lake lint -- --base 987aa4c…`: **pass**, +206/-0 in one file, 24 declarations,
  4 documentation checks, 13 environment linters, no findings (`final-scoped-lint.log`).
- Native LocalAxioms: **24 declarations, zero violations** (`final-native-axioms.log`).
- Ordinary consumer with warnings fatal: **pass**; 20 principal reports all use only `propext`,
  `Classical.choice`, and `Quot.sound` (`final-consumer.log`).
- Actual long-line script: **pass**. Declaration spans: **maximum 19** (`final-spans.log`).
- Source guards, `git diff --check`, clean status, exact parent, and byte comparison: **pass**.
- Disk gates were tested before every build/replay; the final reading is about **16 GiB free**,
  above the 10-GiB floor. A transient parallel-lint dip below 15 GiB blocked the replay until
  space recovered; no threshold was bypassed.

Q1–Q5, including all 20 theorem-by-theorem Q3 dispositions and concrete non-WFS counterexamples,
is in `QUALITY.md`. No supplier or other-direction file was edited. No full verifier, external CI,
push, PR, issue, or comment action was run. **Remaining gap:** none in this direction; coordinator
independent verification and integration remain.
