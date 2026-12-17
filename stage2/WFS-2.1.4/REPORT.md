# WFS §2.1.4 — preservation by the small-object middle functor

## Result and integration scope

`AccessibleFactorization.lean` is a drop-in replacement for the current canonical file
`TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean` at source hash
`a66dbc02d9b52c582162c28112be46bb62b56a8ee27458a53261a741bc2cfc00` (initial work snapshot).
It does not add a parallel construction or a new opaque factorization. It generalizes the existing
accessibility API and proves the new result for the already named `llpRlpFactorizationData`.
No main-checkout file, branch, progress record or verification worktree was edited.

The source also adds the public import `Mathlib.CategoryTheory.Presentable.Finite` for the standard
finite-accessibility/filtered-colimit equivalence. All target declarations live in the canonical
module and namespace, so no forwarding module or compatibility alias is needed.

## Ordinary mathematical proof

Let `I` be small in a locally presentable category `C`, and let `κ` be regular with both endpoints
of every generator `κ`-presentable. Write `μ = I.smallObjectκ` for the independently selected
iteration cardinal of the named factorization.

1. For `f : A ⟶ B` with `A,B` κ-presentable, `Arrow.mk f` is κ-presentable in `Arrow C`. The proof
   uses Mathlib's `Comma.isCardinalPresentable_mk`, specialized by construction to
   `Comma (𝟭 C) (𝟭 C)`. Given a κ-filtered colimit of arrows, a square out of `f` is a pair of legs
   satisfying one equation. The two legs factor through stages and the equation becomes true at a
   later stage; eventual equality of two squares is checked componentwise. This requires the relevant
   filtered colimits, not κ-accessibility of the whole category `C`.
2. Shrinking the resulting representable to universe `w` retains κ-accessibility via the standard
   `shrinkCoyonedaObjCompUliftFunctorIso` and reflection along `uliftFunctor`.
3. The square coproduct is a pointwise small colimit of these accessible representables followed by
   constant copowers. The existing `cellCoproductIso` identifies it with Mathlib's small-object
   coproduct. Pointwise colimits of κ-accessible functors are κ-accessible.
4. The one-step middle object is the pushout of the source and target square coproducts and the
   original source. Pointwise colimit interchange shows κ-accessibility of its left projection. Its
   right projection is the original right functor, so the whole one-step endofunctor is accessible.
   For `Arrow.leftFunc` and `Arrow.rightFunc`, the existing weaker `Comma.fst`/`Comma.snd`
   instances suffice; the stronger global `Arrow` instances requiring `IsCardinalAccessibleCategory
   C κ` are not used.
5. Identity and composition preserve κ-accessibility. At limit stages, and for the final stage, the
   existing pointwise-colimit lemma applies to the colimit cocone of earlier endofunctors. Thus the
   entire `μ`-iteration and its composition with `Arrow.leftFunc` are κ-accessible. There is no
   comparison or equality between `μ` and `κ`.
6. Definitionally, the middle functor of `llpRlpFactorizationData I` is
   `iteration I μ ⋙ Arrow.leftFunc`. This gives `Z.IsCardinalAccessible κ` under the hypotheses
   above. Returning the same named data proves the existential roadmap formulation immediately.
7. At `κ = ℵ₀`, Mathlib's `Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize` is
   the standard wrapper around `isCardinalFiltered_aleph0_iff`. It yields ordinary preservation of
   `w`-small filtered colimits without redefining filteredness or accessibility.

This corrects/generalizes part of the previous §2.1.3 API: the stronger premise
`IsCardinalAccessibleCategory C κ'` was an artifact of its arrow-presentability/projection proof.
The old §2.1.3 statements and named data remain unchanged and still elaborate.

## Declarations and exact target clauses

### New target declarations (in `CategoryTheory.MorphismProperty`)

- `llp_rlpFactorizationData_Z_isCardinalAccessible` proves, for `[IsLocallyPresentable.{w} C]`,
  `[I.IsSmall.{w}]`, regular `κ`, and the two quantified endpoint-presentability instances,
  `(llpRlpFactorizationData I).Z.IsCardinalAccessible κ`. This is the required named,
  actual functorial factorization and its κ-filtered preservation class.
- `exists_llp_rlpFactorizationData_isCardinalAccessibleZ` is the one-line existential corollary
  `∃ F : FunctorialFactorizationData I.rlp.llp I.rlp, F.Z.IsCardinalAccessible κ`.
- `llp_rlpFactorizationData_Z_preservesFilteredColimitsOfSize` specializes both endpoint premises
  to `Cardinal.aleph0.{w}` and concludes `PreservesFilteredColimitsOfSize.{w,w}` for the same named
  middle functor. This is the ordinary filtered-colimit clause.

There is no added `HasSmallObjectArgument`, stability, accessibility-of-`W`/`I`, class-copower,
order-bottom or uniform-cardinality premise in these signatures. `smallObjectκ` regularity and its
order-bottom/suitability structure are derived locally from the existing local-presentability and
smallness argument exactly as in the named data definition.

### Generalized existing API (in `CategoryTheory.SmallObject`)

- `isCardinalAccessible_shrinkCoyoneda_obj` now needs only local smallness, not accessibility of `C`.
- `isCardinalPresentable_arrowMk` uses `HasCardinalFilteredColimits C κ` and the direct comma lemma.
- `isCardinalAccessible_cellCoproduct`, `isCardinalAccessible_squareCoproduct`,
  `isCardinalAccessible_oneStepCompLeft`, and `isCardinalAccessible_oneStep` retain the old size,
  small-index and two endpoint premises, replacing base κ-accessibility by local smallness.
- `isCardinalAccessible_iterationFunctor_obj`, `isCardinalAccessible_iteration`, and
  `isCardinalAccessible_iterationCompLeft` likewise use local smallness and retain independent
  iteration/accessibility cardinals `κ` and `κ'`.

No new global instance competes with Mathlib's stronger `Arrow` accessibility instances. The local
uses of the weaker comma projections are explained in source comments. No converses, universal
colimit preservation, creation of colimits, or cocompleteness of arbitrary targets is asserted.

## Actual non-vacuity evidence

The existing `emptyToUnitMorphismProperty` in `Type w` is compiled with its smallness instance and
new local proofs that every generator's source (`PEmpty`) and target (`PUnit`) is
`Cardinal.aleph0.{w}`-presentable. The new anonymous example concludes ordinary filtered-colimit
preservation for its actual named factorization middle functor. The previous `IsAccessible` example
also remains checked. These are real instances of both endpoint premises, not a vacuous terminal
category example.

The optional roadmap computation of the one-step middle as `X ⊔ Y`, followed by the explicit
injection/surjection factorization, is **deferred**. It requires a faithful computation of Mathlib's
dependent square-index coproduct and pushout. No unrelated factorization is substituted for it, and
the main conclusion is not weakened.

## Q1–Q5

### Q1 — Mathlib duplicates

Checked the pinned sources, not just names: `Presentable/Basic.lean`, `Finite.lean`, `Comma.lean`,
`Limits.lean`, and the small-object modules. Mathlib already supplies the crucial generalized comma
presentability result, the projection instances and the finite filtered equivalence; the proof uses
those rather than duplicating them. No existing Mathlib theorem asserting κ-accessibility of this
specific named factorization was found. A general web search for the HTT preservation route returned
no results; the formal proof above is self-contained and does not rely on that search.

### Q2 — Tau Ceti duplicates, history and open work

The current file and its complete three-commit history were read. `git log -S` finds no previous
`llp_rlpFactorizationData_Z_isCardinalAccessible`; `tauceti/main` has no matching target declaration
or formula. The previous batch's §2.1.3 data and iteration results are reused and generalized rather
than rebuilt. Live GitHub API searches on 2026-12-17 returned `total_count: 0` for:

- open TauCeti PRs containing `WeakFactorizationSystems`;
- open TauCeti PRs containing `AccessibleFactorization`;
- open roadmap `intention` issues containing `WeakFactorizationSystems`.

Thus no competing exact work was found. The other swarm member owns only AL §1.2.1 equifiers.

### Q3 — Premises and countermodels

For the three target declarations:

- `Category C`, `I`, `κ`, and the `Fact κ.IsRegular` parameter are structural: they are required to
  state the morphism classes and `IsCardinalAccessible κ`. Regularity is not silently removed or
  replaced with an unnamed weaker convention.
- Local presentability: **ordinary countermodel, uncompiled**. For the existential factorization
  clause, take the empty category and `I = ⊥`. The arrow category and middle functor are empty;
  factorization and conditional κ-filtered preservation hold vacuously. The category has no initial
  object, hence is not locally presentable. This countermodel concerns the existential conclusion;
  the named `llpRlpFactorizationData` constructor itself structurally needs the local-presentability
  instance. This distinction is intentional.
- Smallness: **ordinary countermodel, uncompiled**, as already described in the preceding batch's
  checks. In `Type u`, let `I = ⊤`, all maps, a proper class at that universe. Maps with RLP against
  all maps are bijections, and every map has LLP against bijections. Factor `f` as `f ≫ 𝟙`; the
  middle functor is `Arrow.rightFunc`, which has the required accessibility by the comma projection
  argument. Local presentability still holds. This shows smallness is sufficient, not necessary.
- Left endpoint presentability: **declined**. No counterexample without it was established or
  formalized. Its use in this small-object proof alone is not evidence of necessity; another
  factorization could be accessible even when the canonical square-representable argument is not.
- Right endpoint presentability: **declined** for the same explicit reason, independently of the
  left premise. Neither premise is called necessary, duplicated, or hidden in a stronger class.

For the generalized helper signatures, local smallness is needed to state the shrunk representable;
filtered-colimit existence is needed by the specific standard comma/coproduct constructions; the
iteration/order/suitability parameters are the data needed to form those named iterations. No
necessity claim is made for these implementation parameters beyond their role in stating the named
constructions. In particular, the old base-accessibility premise was dropped rather than retained
merely because an earlier proof used it.

### Q4 — Section variables and quantifier scope

`accessible-factorization-checks.log` records full `@` signatures. The main signature has exactly one
universally quantified left-endpoint instance and one right-endpoint instance, each over `I.toSet`,
at the same explicit cardinal. The filtered theorem uses exactly one of each at `ℵ₀`. The iteration
signatures keep both cardinals explicit. `omit [...] in` prevents unused colimit/local-smallness
section variables from entering the shrink and arrow declarations.

### Q5 — Proof lengths

The three new proofs are respectively nine, one and two tactics/lines of mathematical assembly.
The generalized comma proof is one term. The added projection plumbing is four/five lines. The
largest modified proof, the existing transfinite induction, remains below 50 lines; no long proof
was introduced.

## Verification actually performed

Using the required pinned Lean 4.37 wrapper, from this member directory:

```text
python3 ../../../.skill/tauceti-contribute/scripts/tauceti.py --repo ../../.. \
  lake env lean .ultramath/smxrwra8q/m1/AccessibleFactorization.lean
```

The final `accessible-factorization.log` is empty: zero errors and zero warnings. A source-and-log
fingerprint is recorded in `final-source.sha256`.

A second copy with appended `#check @...` and `#print axioms ...` commands was elaborated with the
same wrapper. Its log contains every new/changed principal signature and the axiom report for all
sixteen checked declarations, including the named data and the previous accessibility corollaries.
Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

The final source scan finds no `sorry`, new axiom, `native_decide`, `set_option`, `nolint`, line over
100 characters, new default simp attribute or meta automation. The earlier scratch `Outline.lean`
contains intentional `sorry` placeholders only as the required pre-construction compiling outline;
it is not the deliverable. Exact useful failures and their resolutions are in `FAILURES.md`.

This is pinned elaboration and source/axiom checking only. It is **not** scoped PR verification,
repository integration, a repository-wide build, or a claim of PR CI/lint success. Those remain for
the coordinator after integrating and committing the TauCeti-only source change.
