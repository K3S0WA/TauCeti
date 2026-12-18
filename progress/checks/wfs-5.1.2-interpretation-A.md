# TauCeti WFS §5.1.2 audit — `retract-class-semantics`

verdict: statement checked

Scope: mathematical statement and proposed public realization only. No canonical §5.1.2 declarations were present at the audited tree; the standalone audit supplies ordinary public typed witnesses without editing or endorsing an implementation. TauCeti upstream `7c1dc625ec` is an ancestor of observed HEAD `21fc491f55`, which includes `7006cc7316` and `b3538f4bfe`; pinned Mathlib is `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Revisions and source excerpts: `sources.log`.

## Q1 — source/result

- Source: `.scratch/TauCetiRoadmap/TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:334-345`. In particular, §5.1.2 at lines 341-343 says retracts of comonad-coalgebra carriers and retracts of monad-algebra carriers form a WFS realized by the given factorization. §5.1.1 supplies `fact`, comonad, monad, and distributive law; the distributive law is not needed for this particular proof.
- `Suggested.lean:100-145` (§5.1.1) and actual `TauCeti/CategoryTheory/MorphismProperty/Algebraic.lean:39-70,120-161` supply that data. `Suggested.lean:34-38` is the separate, stronger accessibility definition, not a premise here.
- The result is `IsWeakFactorizationSystem A.leftClass A.rightClass`, **not** an unconditional result for the enclosing parameters `L,R`. No equality of those parameters with the underlying classes is asserted.

## Q2 — public predicates, orientation, imports, axioms

- Exact checked declarations: `CategoryTheory.MorphismProperty.AlgebraicWFS.leftClass`, `.rightClass`, `.leftClass_eq_leftRetracts`, `.rightClass_eq_rightRetracts`, `.realizedData`, `.hasFactorization`, `.isWeakFactorizationSystem` (`audit.lean:24-30,62-84,100-120`). Dot associations `A.leftClass`, `A.rightClass`, `A.realizedData`, `A.isWeakFactorizationSystem` are checked at `audit.lean:127-133` and again from `consumer.lean`.
- The predicates are exactly `∃ c : A.toComonad.Coalgebra, Nonempty (RetractArrow f c.A.hom)` and its monad-algebra dual. Thus `c`/`b` is shared by the carrier and the retract witness; this is not a claim that `f` itself carries a structure. `RetractArrow f c.A.hom` means **f is a retract of the coalgebra carrier**, not conversely.
- The orientation is typed explicitly at `audit.lean:48-60`: left has `i := c.a`, `r := A.copoint.app c.A`, and `c.counit : i ≫ r = 𝟙 _`; right has `i := A.point.app b.A`, `r := b.a`, and `b.unit`.
- Only ordinary public imports `Algebraic`, `Realization`, and pinned `Mathlib.CategoryTheory.Monad.Algebra` are used (`audit.lean:1-7`). `Suggested.lean` is not imported. `audit.log` and `consumer.log` report only `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx` and no warning.

## Q3 — missing premises / circularity

- Missing premises: **none**. Created premises: **none**. In particular, no `IsWeakFactorizationSystem L R`, cardinality, local-presentability, accessibility, or generation premise occurs in `audit.lean:15-18,86-120`.
- The two hypotheses of existing `FunctorialFactorizationData.isWeakFactorizationSystem_realized` (`Realization.lean:291-296`) are discharged, not assumed: `audit.lean:86-98` uses direct Comonad-to-Copointed and Monad-to-Pointed forgetful structures (`audit.lean:32-46`) on `A.toComonad.cofree.obj f` and `A.toMonad.free.obj f`.
- The final theorem (`audit.lean:110-115`) uses only this forward realization theorem after the two class identities. It does not use the WFS-only `_of_wfs` constructions, `Realization.lean:446-520`, §3.3.2, or §5.2.3, so there is no conditional-helper or circularity gap.

## Q4 — size, universe, privilege

- Checked for arbitrary `{C : Type u} [Category.{v} C]` with implicit arbitrary enclosing `L,R` (`audit.lean:15-18`), and the separate-import consumer uses the same universes. Existentials over the full (co)algebra types remain in `Prop`; no smallness bound is needed.
- Accessibility/local presentability belongs to `IsAccessibleWFS` and `AlgebraicWFS.IsAccessible`, not to §5.1.2. Their absence does not leave a mathematical gap.
- Reads only; all writes are in `.ultramath/smxt6zgg8/m2/`. No canonical source, tooling, PR, issue, comment, pin, push, or ownership change was made. The draft PR6357 was not used.

## Q5 — structured witnesses, named factorization, realization

- Left-to-right inclusion: a coalgebra carrier retracts to `A.i.app c.A` by `audit.lean:48-53`; transitivity gives `A.fact.leftRetracts` at lines 65-68. Reverse inclusion: the cofree coalgebra on `g` has carrier `A.lFun.obj g`, hence underlying arrow `A.i.app g` (lines 69-72). The dual proof uses the algebra unit and free algebra (lines 55-60,76-84). Pinned structures/free construction are at `.lake/packages/mathlib/Mathlib/CategoryTheory/Monad/Algebra.lean:40-62,173-198`; `Comonad.cofree` is the generated dual.
- Existing `Realization.lean:27-44,74-80` types `F.realizedData` for `(F.leftRetracts,F.rightRetracts)`, and lines 291-296 prove WFS for that pair. It cannot silently be reused as data for `(A.leftClass,A.rightClass)`.
- The proposed named `A.realizedData` is correctly and independently typed for the source classes at `audit.lean:100-108`, retaining original `A.fact.Z/i/p/fac`; `hi/hp` use cofree/free factor maps and identity retracts. Field equalities are checked at lines 122-125. `A.hasFactorization` uses that named data at lines 117-120. The WFS proof then transports the existing realization along the two checked class identities.

## Checks and artifacts

- `audit.lean` — focused standalone source; lines above are the complete argument and dot-notation examples.
- `audit.log` — successful Lean 4.37.0 check and axiom report.
- `consumer.lean`, `consumer.log` — successful separate ordinary-import public API check and exported-theorem axiom report.
- `sources.log` — exact revisions, toolchain, pin, and numbered source blocks.
- Commands were only the focused `lake env lean audit.lean`, emission of that one audit module, and a direct Lean check of `consumer.lean`; no whole-library build was run or claimed.
