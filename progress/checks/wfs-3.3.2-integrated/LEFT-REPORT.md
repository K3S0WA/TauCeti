# WFS §3.3.2 — LEFT final report

## Exact committed result

- Worktree: `verify-pointed-isofibrations`, branch `wfs/cloven-left-accessible`.
- Head: `802a6b2237367e9a24aad52c20e608c599c88470`.
- Required base/ancestor: `987aa4c88476e11c0d453331c1898c14f27192a0`.
- Clean tree; only changed file:
  `TauCeti/CategoryTheory/MorphismProperty/ClovenLeftAccessible.lean` (+115/−0).
- Final source SHA-256:
  `56031625ce1e5565dc9d0e731281cdb018011fd72ef7a25d2f7b9581f6b73da4`.
- The copy `ClovenLeftAccessible.lean` beside this report is byte-identical to the committed
  source. `Consumer.lean` is an ordinary-public-import verification artifact, not a library file.

## Mathematical content

The 12 declarations provide, for arbitrary `F : FunctorialFactorizationData L R`:

1. accessibility of `ClovL F` from base accessibility and `F.Z.IsAccessible`, using the supplier
   `F.lFun_isAccessible` and the copointed-coalgebra accessibility theorem;
2. unconditional creation of colimits by `ClovL.forget F`, colimits from base cocompleteness, and
   local presentability from base local presentability plus middle-functor accessibility;
3. the existing isofibration instance transported through `ClovL.forget`, and a left-adjoint
   instance from created colimits and the locally-presentable adjoint functor theorem;
4. `ClovL.retractArrow`, `ClovL.leftRetracts`, and the named retract-argument construction
   `ClovL.ofLeftClass` with its object computation;
5. the exact strict-image characterization `ClovL.mem_image_iff` and equality
   `ObjectProperty.ofObj (ClovL.forget F).obj = L.objectPropertyArrow` under the WFS instance.

The consumer specializes this to `IsAccessibleWFS.functorialFactorizationData` and checks local
presentability, left adjoint, isofibration, exact image, colimits, and creation. On `Type 0` it
checks both directions concretely: the identity on `Bool` is in the image via `ofLeftClass` and has
its canonical retract, while the nonidentity `Bool ⟶ PUnit` is outside it.

## Exact-head gate

All commands used the pinned wrapper with absolute paths and `TMPDIR=repo/.scratch`; every
build/replay started with at least 15 GiB free, one build at a time in this worktree.

- `lake build --wfail TauCeti.CategoryTheory.MorphismProperty.ClovenLeftAccessible`: **pass,
  3,082 jobs** (`final-build.log`).
- Warning-fatal replay of the committed source: **pass, empty log**
  (`final-source-replay.log`).
- `lake lint -- --base 987aa4c…`: **pass**, 21 declarations, 13 environment linters, no findings
  (`final-scoped-lint.log`). The sole preliminary naming finding was corrected and all checks were
  rerun on the final head.
- Native LocalAxioms: **21 declarations, zero violations** (`final-native-axioms.log`).
- Ordinary-import consumer with warnings fatal: **pass**; all six axiom reports contain only
  `propext`, `Classical.choice`, and `Quot.sound` (`final-consumer.log`).
- Twelve principal ordinary-import signature/axiom reports: **pass, standard-only**
  (`final-principal-axioms.log`).
- Actual TauCetiTools long-line check: **pass** (`final-long-lines.log`). Declaration spans:
  **12 declarations, maximum 11 lines** (`final-declaration-spans.log`).
- `git diff --check`, forbidden-construct scan, one-file scope, clean-head/hash checks: **pass**.
  No `sorry`, new axiom, `native_decide`, `set_option`, anonymous example, or library
  Consumer/Checks/Examples file was added. No full verifier, push, PR, issue, comment, external
  CI, supplier edit, or other-direction edit was performed.

## Q1–Q5 and remaining gap

`QUALITY.md` contains the full Q1–Q5 report and theorem-by-theorem Q3 dispositions, including an
explicit `(⊤, ⊤)` non-WFS countermodel for the exact-image results and the concrete
`Bool ⟶ PUnit` failure for the `ofLeftClass` membership premise. Maximum declaration span is 11.

There is **no remaining mathematical or local-gate gap** for the left direction. A live open-PR
scan is marked declined in Q2 because external PR/issue interaction was prohibited; coordinator
independently performs ownership, verification, and integration.
