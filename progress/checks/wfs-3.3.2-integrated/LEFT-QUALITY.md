# WFS §3.3.2 LEFT — quality pass

Head: `802a6b2237367e9a24aad52c20e608c599c88470`
Base: `987aa4c88476e11c0d453331c1898c14f27192a0`
Source: `TauCeti/CategoryTheory/MorphismProperty/ClovenLeftAccessible.lean` (+115/−0).

## Q1 — Mathlib duplicates

checked — Searched the pinned Mathlib and Tau Ceti sources for cloven accessibility,
local-presentability, left-adjoint, retract, and strict-image declarations. The implementation uses
`CopointedEndofunctor.Coalgebra.isAccessibleCategory`, `forgetCreatesColimits`,
`isIsofibration_forget`, `FunctorialFactorizationData.lFun_isAccessible`,
`Functor.isLeftAdjoint_of_preservesColimits`, and `leftRetracts_eq_of_wfs`; it does not reprove
those suppliers. `AlgebraicWFS.coalgebraRetract` requires a comonad coalgebra and is not the
copointed-endofunctor result. No existing `ClovL` strict-image or local-presentability package was
found.

## Q2 — Tau Ceti duplicates on main and open PRs

declined — The exact integrated base and local Tau Ceti tree contain no competing
`ClovenLeftAccessible` module or `ClovL` image/local-presentability declarations. A live open-PR
and issue scan was not performed because the task explicitly prohibits PR/issue interaction. The
coordinator retains the independent ownership/integration check.

## Q3 — hypotheses, theorem by theorem

The countermodel used for the WFS dispositions is on `Type 0`: take `L = R = ⊤` with the
identity-left factorization data (`Z = Arrow.leftFunc`, `i_f = 𝟙`, `p_f = f`). These are valid
functorial factorization data because both class fields are automatic, but `(⊤, ⊤)` is not a WFS.
For `f : Bool ⟶ PUnit` the unique map, `L f` holds, yet `f` has no cloven-left structure: its two
section equations would make it an isomorphism. Hence the strict cloven image is the
isomorphisms, not `⊤`. This countermodel satisfies every other hypothesis of the relevant
statement.

- `isAccessibleCategory`: declined for `[IsAccessibleCategory C]` and `[F.Z.IsAccessible]`. They
  are precisely the inputs of the supplier route (the first also makes `Arrow C` accessible and the
  second proves `F.lFun` accessible). No claim that every possible cloven category without them is
  nonaccessible is made, and no alternative-route countermodel was constructed.
- `forgetCreatesColimitsOfSize`: n/a — there are no non-structural hypotheses; creation is
  inherited directly from the copointed coalgebra forgetful functor.
- `forget_isIsofibration`: n/a — there are no non-structural hypotheses; this is the existing
  copointed-coalgebra isofibration instance transported through `ClovL.forget`.
- `hasColimitsOfSize`: declined for `[HasColimitsOfSize C]`. This is the sufficient base hypothesis
  needed by creation; the theorem does not assert that colimits of cloven maps cannot exist for a
  different reason without it. No independent necessity countermodel was constructed.
- `isLocallyPresentable`: declined for `[IsLocallyPresentable C]` and `[F.Z.IsAccessible]`. The
  first supplies base accessibility, cocompleteness, and local smallness; the second supplies
  accessibility of the cloven category. These are the roadmap's sufficient hypotheses, not an
  asserted necessary characterization, and no countermodel without either was constructed.
- `forget_isLeftAdjoint`: declined for the same two hypotheses. Base local presentability supplies
  the target's local smallness and the source's colimits, while middle-functor accessibility
  supplies source local presentability for the adjoint functor theorem. No necessity claim or
  countermodel without either is made.
- `retractArrow`: n/a — no non-structural hypotheses; the coalgebra counit is exactly the retract
  equation.
- `leftRetracts`: n/a — deliberately no WFS hypothesis is present; the construction uses only the
  cloven object and its canonical retract.
- `ofLeftClass`: checked — without the WFS instance, the `(⊤, ⊤)` countermodel above and the same
  `f` satisfy `L f` but admit no cloven structure. Without `hf : L f`, use the genuine WFS
  `(isomorphisms (Type 0), ⊤)` and its identity-left factorization: the same nonisomorphism `f`
  satisfies the WFS hypothesis but has no cloven structure. Thus neither premise is removable.
- `ofLeftClass_obj`: declined — the WFS instance and `hf` are the formation data of `ofLeftClass`;
  the displayed object equality is then definitional (`rfl`). There is no proposition independent
  of those formation data for which a separate necessity countermodel would be meaningful.
- `mem_image_iff`: checked — in the `(⊤, ⊤)` countermodel above, `f` belongs to `L` but is outside
  the strict image, so the claimed iff fails without the WFS instance. There are no other
  non-structural hypotheses.
- `image_forget`: checked — the same countermodel makes `ObjectProperty.ofObj (forget F).obj` the
  isomorphisms while `L.objectPropertyArrow = ⊤`, so the equality fails without the WFS instance.
  There are no other non-structural hypotheses.

## Q4 — section variables and universes

checked — The only section variables are `C`, its category instance, `L`, `R`, and `F`, all used;
`w`, `v`, and `u` occur in the public statements. Hypotheses are declaration-local rather than
leaked through section variables. The ordinary consumer instantiates the generic package both at
arbitrary universes and at `Type 0`.

## Q5 — proof/declaration spans

checked — `final-declaration-spans.log` reports 12 declarations and maximum span 11 lines, below
50. The actual TauCetiTools `long_lines.py` also passes; no source line exceeds 100 characters.

## Exact-head checks

- clean committed head and one-file TauCeti-only diff: pass; final-source SHA-256
  `56031625ce1e5565dc9d0e731281cdb018011fd72ef7a25d2f7b9581f6b73da4`.
- changed-module `lake build --wfail`: pass, 3,082 jobs (`final-build.log`).
- changed-source `lean -DwarningAsError=true`: pass (`final-source-replay.log`).
- exact-base `lake lint -- --base 987aa4c…`: pass, 21 declarations, 13 environment linters, no
  findings (`final-scoped-lint.log`). An earlier run found only the creation-instance underscore;
  `forgetCreatesColimitsOfSize` corrected it and the final head was rebuilt and replayed.
- native LocalAxioms: 21 declarations, zero violations (`final-native-axioms.log`).
- ordinary-import consumer: all conclusions, created colimits, a concrete identity image/retract,
  and exclusion of `Bool ⟶ PUnit` pass (`final-consumer.log`). Its six axiom reports are
  standard-only.
- principal API: 12 ordinary-import axiom reports, all only `propext`, `Classical.choice`, and
  `Quot.sound` (`final-principal-axioms.log`).
- forbidden constructs, anonymous examples, library Consumer/Checks/Examples files, new axioms,
  `native_decide`, `sorry`, and `set_option`: none in the committed source.
