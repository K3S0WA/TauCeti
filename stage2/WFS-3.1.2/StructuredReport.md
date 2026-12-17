# WFS §3.1.2: structured lifting report

## Outcome

The literal arbitrary-enclosing-class equivalence in the task is **false**. It cannot have a
sound Lean proof without changing the statement. The obstruction is not a missing proof helper:
`FunctorialFactorizationData L R` assumes only `F.hi` and `F.hp`, whereas GKR footnote 3 makes the
retracts of the factors the realized classes.

I formalized both:

1. a complete counterexample to the literal equivalence; and
2. a complete, compiling proof of the source-faithful theorem for the realized retract classes,
   together with the exact strengthened characterization for arbitrary enclosing `L,R`.

No canonical Tau Ceti file, pin, Lake file, toolchain, PR, issue, or comment was changed or opened.
The corrected results below are not presented as proofs of the false literal target.

## Exact files

- `Realization.lean`: generic candidate library code, 509 lines. It has copyright and module
  headers, public mathematical imports, declarations in the existing factorization namespace,
  docstrings, and no accessibility-specific content.
- `Downstream.lean`: a separate ordinary `import Realization` consumer. It contains the concrete
  non-vacuity checks and the counterexample `literal_equivalence_is_false`.
- `Audit.lean`: principal `#check` commands and `#print axioms` reports.
- `verification.log`: final toolchain, command, exit-status, signature, axiom, line-length, and
  source-token audit record. The separate consumer and audit exit with status 0.
- `realization.log` and `realization-olean.log`: clean candidate compilation logs (both empty on
  success). `downstream.log` is the earlier successful separate-import run (also empty on success).
- `audit.log`: the principal signatures and axiom report.
- `Failed-Realization-01.log` through `Failed-Realization-06.log`: retained failed elaboration
  states and exact error output. These document the failed direct existential/retract statement,
  dependent rewrite attempts, and superseded packaging of the diagonal lift. `Probe.lean` and
  `probe.log` retain the early independent counterexample check; `Api.lean` and `api.log` retain
  the retract API signatures used.

## Conditions and principal signatures

For `f : Arrow C`, the public conditions expand as

```lean
def HasFirstFactorCoalgebra (F : FunctorialFactorizationData L R) : Prop :=
  ∀ f : Arrow C, ∃ A : CopointedEndofunctor.Coalgebra F.lFun F.copoint,
    A.obj = F.lFun.obj f

def HasSecondFactorAlgebra (F : FunctorialFactorizationData L R) : Prop :=
  ∀ f : Arrow C, ∃ A : PointedEndofunctor.Algebra F.rFun F.point,
    A.obj = F.rFun.obj f
```

Thus these are not unfixed `Nonempty (Coalgebra ...)` conditions. Public introduction and
elimination are `hasFirstFactorCoalgebra_of`, `exists_coalgebra_obj`,
`hasSecondFactorAlgebra_of`, and `exists_algebra_obj`.

The source-faithful principal theorem is

```lean
isWeakFactorizationSystem_realized_iff (F : FunctorialFactorizationData L R) :
  IsWeakFactorizationSystem F.leftRetracts F.rightRetracts ↔
    HasFirstFactorCoalgebra F ∧ HasSecondFactorAlgebra F
```

There is no WFS instance or other hidden premise in its backward implication. The backward
constructor is also exposed independently as `isWeakFactorizationSystem_realized`.

The complete characterization for arbitrary enclosing classes is

```lean
isWeakFactorizationSystem_iff_realization (F : FunctorialFactorizationData L R) :
  IsWeakFactorizationSystem L R ↔
    F.leftRetracts = L ∧ F.rightRetracts = R ∧
      HasFirstFactorCoalgebra F ∧ HasSecondFactorAlgebra F
```

The two class identities are explicit mathematical content, not hidden typeclass assumptions.
They are exactly what is missing from the literal target. The full checked signatures, including
all universes and binders, are in `audit.log`.

## Realization semantics and uniqueness

For a morphism `f`, the definitions are

```lean
leftRetracts F f  := ∃ g : Arrow C, Nonempty (RetractArrow f (F.i.app g))
rightRetracts F f := ∃ g : Arrow C, Nonempty (RetractArrow f (F.p.app g))
```

`Nonempty` is needed here because `MorphismProperty` is Prop-valued while `RetractArrow` is data.
Every first or second factor is a member by the identity retract, giving `realizedData` and
`hasFactorization_realized` without assuming a WFS.

If `IsWeakFactorizationSystem L R` holds, `leftRetracts_eq_of_wfs` and
`rightRetracts_eq_of_wfs` prove `leftRetracts F = L` and `rightRetracts F = R`. One containment
uses `F.hi`/`F.hp` and stability of the lifting classes under retracts. The other uses
`RetractArrow.ofLeftLiftingProperty` or `RetractArrow.ofRightLiftingProperty` on `F.fac_app`.
Consequently, a functorial factorization can realize only the WFS whose classes are these
retract classes. This is the formal content of GKR footnote 3; uniqueness is proved, not merely
asserted.

## Mathematical proof

### WFS implies cloven structures

For each `f`, `firstFactorSelfSquare` has top `i_(i_f)`, left `i_f`, right `p_(i_f)`, and bottom
`𝟙`. Its commutativity is `F.fac_app`. Since `i_f` is in `L` by `F.hi` and `p_(i_f)` is in `R` by
`F.hp`, the WFS lifting theorem gives a chosen `firstFactorLiftStruct`. Its map is the named
`firstFactorSection`, satisfying

- `i_f ≫ section = i_(i_f)`;
- `section ≫ p_(i_f) = 𝟙`.

The packaged `firstFactorCoalgebra` has object exactly `(F.lFun).obj f`, structure square
`(𝟙, section)`, and copoint law checked componentwise.

Dually, `secondFactorSelfSquare` has top `𝟙`, left `i_(p_f)`, right `p_f`, and bottom `p_(p_f)`.
The chosen `secondFactorRetraction` satisfies

- `i_(p_f) ≫ retraction = 𝟙`;
- `retraction ≫ p_f = p_(p_f)`.

The packaged `secondFactorAlgebra` has object exactly `(F.rFun).obj f`, structure square
`(retraction, 𝟙)`, and point law checked componentwise. Public `obj` and `str` component
computation lemmas are adjacent to both constructors. No monad, comonad, multiplication,
associativity, or coassociativity structure is introduced.

### Cloven structures imply the realized WFS

For arbitrary coalgebra `A` and algebra `B` and an arrow square `φ : A.obj ⟶ B.obj`, the named
`structuredLiftMap` is

```lean
A.str.right ≫ F.Z.map φ ≫ B.str.left
```

The two public triangle proofs explicitly use:

- the coalgebra counit equations, including `A.str.left = 𝟙`;
- the algebra point equations, including `B.str.right = 𝟙`;
- the two structure-square commutativity equations;
- `F.i.naturality` for the left triangle and `F.p.naturality` for the right triangle.

This yields `hasLiftingProperty_of_coalgebra_algebra`, and rewriting the exact-object equations
gives `hasLiftingProperty_i_p` for every first and second factor. The calculation uses no
`eqToHom`, `erw`, `HEq`, or object-cast repair.

`hasLiftingProperty_of_leftRetracts_rightRetracts` transports this through
`RetractArrow.leftLiftingProperty` and `RetractArrow.rightLiftingProperty`. Finally,
`IsWeakFactorizationSystem.mk'` combines lifting, the exhibited realized factorization, and the
proved retract closure of both realized classes. The backward proof never installs or assumes a
WFS instance.

## Why the literal target is false

`Downstream.lean` defines `topIdentityLeft` on any category by

```lean
Z := Arrow.leftFunc
i := 𝟙 Arrow.leftFunc
p := Arrow.leftToRight
```

with both enclosing properties `⊤`. This factors `f` as `𝟙 ≫ f`. At every specified first factor
the identity arrow is a coalgebra: the iterated first factor and copoint are identities. At every
specified second factor the identity arrow is an algebra: the iterated second factor is the same
arrow and the point is the identity square. Both exact-object conditions therefore hold.

But `(⊤,⊤)` is not a WFS on `Type 0`. If it were, every map would lift against every map. The
self-square with top and bottom identities for `Empty ⟶ Bool` would then provide a lift
`Bool ⟶ Empty`, evaluated at `true` to obtain a contradiction. The theorem
`literal_equivalence_is_false` negates precisely the requested equivalence for this data. Widening
with `FunctorialFactorizationData.ofLE` leaves the factors and their structures unchanged, which
is the general source of the error.

## Non-vacuity and downstream checks

`Downstream.lean` proves the genuine WFS `(isomorphisms, ⊤)` using the identity-left factorization
and instantiates it on `Type 0`. For the explicit non-identity map `Bool ⟶ PUnit`, the checks show:

- the first-factor arrow is `𝟙 Bool`;
- the second-factor arrow is the original map;
- both visible factor middle objects are `Bool`;
- the WFS-induced coalgebra and algebra have exactly the required objects;
- both existential conditions hold;
- the imported `structuredLift` computation and left triangle typecheck.

This is an ordinary separate import, not `import all` or same-file transparency. The pinned
library does contain the range factorization data, but not a ready-made surjective/injective WFS
instance suitable for this convenience check. I therefore used the proved identity-left WFS and
do not claim to have exercised the strong range-factorization example.

## Q1–Q5 review

- **Q1 Mathlib duplicates — checked.** I searched the pinned factorization, WFS, retract-argument,
  lifting, and pointed-endofunctor sources. The new realized-class, exact-structure, and
  structured-lift declarations are absent. Current Mathlib `master` was also checked at
  <https://github.com/leanprover-community/mathlib4/tree/master/Mathlib/CategoryTheory/MorphismProperty>;
  the downloaded `Factorization.lean`, `WeakFactorizationSystem.lean`, and `RetractArgument.lean`
  contain no coalgebra/algebra realization API. Existing general retract/lifting theorems are
  reused rather than reimplemented.
- **Q2 Tau Ceti duplicates — checked with a rebase warning.** The pinned checkout has no duplicate.
  Current upstream Tau Ceti `main` (`3777c6a…` when checked) no longer has the local
  `MorphismProperty/Factorization.lean` path, so a future canonical commit requires reconciliation
  with that new layout first. GitHub open-PR text searches for `FunctorialFactorizationData`,
  `HasFirstFactorCoalgebra`, `leftRetracts`, and `WeakFactorizationSystem` returned only #59134
  for the first query, and it concerns homotopy orbits rather than WFS realization. The parallel
  direct-arrow swarm attempt is not an upstream PR; the coordinator must deduplicate it on merge.
- **Q3 Hypotheses — declined for two minimality checks, otherwise explicit.** The class identities
  in the arbitrary-class characterization are forced by the formal counterexample. No accessibility,
  smallness, local-presentability, cardinal, nonemptiness, monad, or additional category hypothesis
  was added. `Category C`, the data `F`, and `L,R` are needed to state the results, and the backward
  theorem has no WFS premise. I did not construct separate examples proving independence of the
  coalgebra-only and algebra-only conditions, nor a separate minimal-premises analysis of the
  forward WFS implication; those two Q3 minimality checks are declined, not silently claimed. The
  conjunction itself is retained exactly as the roadmap content.
- **Q4 Section variables — checked.** The `@`-signatures in `audit.log` expose all binders. The
  structured-lift API and backward theorem have no WFS instance; forward witness declarations have
  exactly the stated WFS instance. There are no optional hidden premises or unused universe
  parameters, and the build emits no unused-argument warnings.
- **Q5 Proof sizes — checked.** The public construction is split into component equations, named
  lift maps, triangle lemmas, retract transport, class identification, and short corollaries. No
  declaration/proof span exceeds 50 lines; each structured triangle is shorter than that. All Lean
  source lines in `Realization.lean` and `Downstream.lean` are at most 100 columns.

All unfolds used by the API are documented through `mem_leftRetracts_iff`,
`mem_rightRetracts_iff`, factor computation lemmas, `structuredLift_l`, the two structured
triangle lemmas, and the WFS-structure `obj`/`str` computation lemmas. Named sections, retractions,
and cloven structures precede their existential corollaries.

## Verification and deferred items

Final verification used checkout `8a9b764659f54f441b1fcd49043acaf511f6e053`, pinned Lean
`4.37.0`, and the required wrapper at `2026-12-17T22:29:25Z`. The exact commands and outputs are in
`verification.log`; the direct candidate build, its independently addressed `.olean` build, the
ordinary downstream import, and the audit all exit 0.

`#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` for both principal
equivalences, the backward constructor, both WFS witness constructors, `structuredLift`, and the
literal counterexample. There is no `sorry`, `admit`, new axiom, `native_decide`, `set_option`,
`unsafe`, meta code, `erw`, `HEq`, `eqToHom`, or compatibility alias. The first broad text scan in
`verification.log` matched only the word `compatible` in two docstrings; the exact follow-up scan
is clean.

No PR-shaped verifier or external CI was run or claimed; that remains deferred to the coordinator
after any target correction, source-layout rebase, and committed Tau Ceti-only change. Full cloven
category checks from §3.3 and all AWFS material are out of scope. The literal target itself is
blocked pending correction, as recorded on the swarm board; the complete proved alternative is the
retract-class theorem above.
