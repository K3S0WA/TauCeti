# WFS §3.1.2 — direct arrow/retract direction

## Status and source fidelity

**The literal arbitrary-enclosing-class target is false and is not claimed proved.**
GKR Lemma 3.1 is about the WFS *realized* by the factorization. Footnote 3 defines its classes as
retracts of the first and second factors. I formalized that complete statement and its uniqueness
theorem, and separately formalized a counterexample to the requested strengthening using arbitrary
`L,R`.

No canonical TauCeti source, pin, tool, PR, issue or comment was changed or created.

## Exact files

- Production candidate: `TauCeti/CategoryTheory/MorphismProperty/Realization.lean` under this
  member directory. This is the proposed canonical home; it has generic imports only and is 366
  lines including copyright, module documentation and API documentation.
- `Counterexample.lean`: the identity-left counterexample (91 lines).
- `Examples.lean`: non-vacuity and ordinary downstream-import checks (108 lines).
- `Audit.lean` and `Audit-final.log`: principal `#check` output and axiom reports.
- `Realization-final.log`, `Counterexample-final.log`, `Examples-final.log`: successful compilation,
  all with no diagnostics.
- `Candidate.log`: successful combined production/counterexample/example run.
- `Failed-*.log` and the exploratory `Forward.lean`, `DirectLifting.lean`, `Realized.lean`: retained
  intermediate states and exact errors, not the final candidate.
- Local `.olean` symlinks under `TauCeti/` only align the ordinary-import test with the existing
  pinned build; they are not source deliverables.

## Principal statements

The exact factor-structure predicates are

```lean
∀ f : Arrow C, ∃ A : CopointedEndofunctor.Coalgebra F.lFun F.copoint,
  A.obj = F.lFun.obj f
```

and the pointed-algebra dual with `A.obj = F.rFun.obj f`. Thus they concern every arrow, fix the
specific factor object, and impose only the existing one-law (co)unit equations. The public
`hasFirstFactorCoalgebra_iff` and `hasSecondFactorAlgebra_iff` give introduction/elimination without
changing that expansion.

The source-faithful realized classes are

```lean
F.leftRetracts l  := ∃ f : Arrow C, Nonempty (RetractArrow l (F.i.app f))
F.rightRetracts r := ∃ f : Arrow C, Nonempty (RetractArrow r (F.p.app f))
```

and the principal proved equivalence is

```lean
theorem isWeakFactorizationSystem_realized_iff
    (F : FunctorialFactorizationData L R) :
    IsWeakFactorizationSystem F.leftRetracts F.rightRetracts ↔
      HasFirstFactorCoalgebra F ∧ HasSecondFactorAlgebra F
```

There is no WFS premise in the backward implication and no global WFS instance introduced.
Uniqueness is proved, not asserted:

```lean
theorem eq_realizedClasses_of_wfs
    (F : FunctorialFactorizationData L R)
    (h : IsWeakFactorizationSystem L R) :
    L = F.leftRetracts ∧ R = F.rightRetracts
```

## Mathematical proof

For the WFS-to-cloven direction at arbitrary original `L,R`, `F.hi/F.hp` and WFS lifting supply:
`i_f` against `p_(i_f)`, respectively `i_(p_f)` against `p_f`. The chosen lifts give Arrow morphisms
`δ = (1,l)` and `μ = (l,1)`. Their two components prove precisely the copointed counit and pointed
unit equations. The named constructions `firstFactorCoalgebraOfLift`, `secondFactorAlgebraOfLift`
and their WFS wrappers expose the actual structures before existential corollaries, with object and
relevant structure-component computation lemmas.

Conversely, let `δ : Lf ⟶ LLf` and `μ : RRg ⟶ Rg` be the supplied structures for a first and second
factor. For the original square `φ = Arrow.homMk a b sq.w : Lf ⟶ Rg`, the explicit diagonal is

```text
δ.right ≫ F.Z.map φ ≫ μ.left.
```

The proof derives componentwise `δ.left = 1`, `δ.right ≫ p_(Lf) = 1`,
`i_(Rg) ≫ μ.left = 1`, `μ.right = 1`, and the two square equations. The left triangle uses
`(F.i.naturality φ).symm`; the right uses `F.p.naturality φ`. Every `Arrow.homMk` and underlying
composition equation is explicit. Existing `RetractArrow.leftLiftingProperty` and
`rightLiftingProperty` transport this lift to arbitrary realized retracts. Transitivity of retract
presentations gives stability under retracts. The same `Z,i,p` form `realizedData`, supplies every
factorization, and Mathlib's `IsWeakFactorizationSystem.mk'` completes the WFS proof.

For uniqueness, a map `l ∈ L` lifts against its second factor by WFS lifting and hence is a retract
of its first factor by the existing retract argument. Conversely retract closure of `L` follows by
rewriting with `h.llp`. The right class is dual, using the right retract argument and `h.rlp`.

## Counterexample to the requested arbitrary-class strengthening

`topIdentityLeft` has `Z = Arrow.leftFunc`, `i_f = 𝟙`, `p_f = f`, and `L = R = ⊤`. Identity
`str` maps give both exact-object structures for every `f`, so the right side of the proposed iff is
true. But `(⊤,⊤)` is not a WFS on `Type 0`: otherwise every map has RLP against every map, hence
self-lifting makes every map an isomorphism. The map `Empty → PUnit` is not an isomorphism.
`not_literal_equivalence_topIdentityLeft_type` formalizes the negation of the exact requested iff.
This also explains why silently adding arbitrary enclosing-class hypotheses would not repair it:
only the actual retract classes determined by the factors can occur on the left side.

## Q1–Q5 review

**Q1.** Pinned Mathlib's `Factorization.lean`, `WeakFactorizationSystem.lean`,
`RetractArgument.lean`, lifting and retract files were inspected directly. The implementation reuses
`mk'`, lifting transport, and the retract argument instead of duplicating them. Current Mathlib
`master` versions of the first two files were fetched and do not contain this realization API.
Tree-wide searches of stored `tauceti/main` `b31dc62b` (2026-12-17T16:45:35Z) found none of the new
names or realization content. That upstream ref does not yet contain the two local supporting
`Factorization.lean` and `Pointed.lean` modules, explaining the 404s from their raw URLs. No current
Mathlib realization declaration was found.

**Q2.** The statement above matches GKR Lemma 3.1 and footnote 3, including the one-law
(co)pointed structures from (2.9)–(2.10). It is not Lemma 2.11 or AWFS Definition 3.2. No
(co)associativity, multiplication, distributive law, accessibility, local presentability, cardinal,
or monad/comonad structure occurs. The literal target differs from this source and is refuted above.

**Q3.** The only universes are `C : Type u` and `[Category.{v} C]`; all arrows and all intermediate
arrow objects are quantified explicitly. No optional class instances are hidden. The retract-class
formulation is structural rather than a new premise. The WFS premise used only for class uniqueness
is shown necessary by the counterexample. For the local `OfLift` constructors' explicit self-lifting
arguments: **declined** to manufacture separate ordinary counterexamples; these arguments are the
input lift data being packaged, not optional ambient assumptions or premises of the principal iff.
There are no other retained non-structural hypotheses.

**Q4.** Examples prove that identity-left factorization realizes a WFS and identify its classes on
`Type 0` as `(isomorphisms,⊤)`. `Bool → PUnit` is a genuine non-isomorphic, nonempty-domain example;
its first and second factor middle objects visibly compute to `Bool`. The downstream file exercises
membership, direct lifting, the principal equivalence, and the named exact-object constructor plus
object computation. The range surjective/injective factorization was not used: its data exists in
Mathlib, but no pinned WFS instance for those classes was found, so no such instance is claimed.
`Examples.lean` imports only the ordinary `Counterexample` module (which publicly imports the
production module), never an import-all module.

**Q5.** All public data are `[expose]` where downstream computation is required. The only explicit
proof unfolds are the documented structure constructors and `copoint`/`point`/`topIdentityLeft` for
their computation laws. Object and component equations are public `@[simp]` lemmas. Final line
counts are above; the direct lifting proof is about 45 lines and the complete backward assembly
about 15 lines. The final files pass a 100-column scan and a scan for sorry/admit/new
axioms/native_decide/set_option/unsafe/meta/erw/HEq/eqToHom/compatibility aliases. Axiom reports
for every principal result and the concrete WFS example contain only `propext`,
`Classical.choice`, and `Quot.sound`.

## Verification and deferred items

The exact production check succeeded with no diagnostics:

```text
python3 .skill/tauceti-contribute/scripts/tauceti.py lake env lean \
  -R .ultramath/smxs3n1qo/m1 \
  -o .ultramath/smxs3n1qo/m1/TauCeti/CategoryTheory/MorphismProperty/Realization.olean \
  .ultramath/smxs3n1qo/m1/TauCeti/CategoryTheory/MorphismProperty/Realization.lean
```

The counterexample, example and audit used the same pinned `lake env` invocation with my member
root prepended to `LEAN_PATH`. They all exited 0. The checkout and output root are identical.
The PR-scoped verifier is deferred to the coordinator after a target commit, as instructed; no CI
result is claimed. The deferred mathematical decision is whether to adopt the source-faithful
retract-class realization target. The literal arbitrary-class target must be corrected, not proved.
