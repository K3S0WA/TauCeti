# WFS 5.1.4 — coalgebra-induced composition

## Result

`AlgebraicCoalgebraProp4RoundTrip.lean` proves the full round trip, rather than only recovery of
the first-factor comonad or reconstructed second-factor monad.

The main theorems are:

- `inducedComp_eq_input`: equality of full exact-arrow `CoalgebraOn K` composites;
- `inducedIdentity_eq_input`: equality of full identity coalgebras;
- `inducedVerticalArrowComp_eq_input`: the indexed/vertical-bundle form;
- `toReconstructedCoalgebra_comp` and `toReconstructedVertical_comp`: forward transported forms;
- `ofCoalgebraArrow_input_comp` and `ofCoalgebraArrow_input_comp_lift`: canonical and pointwise
  lifting-operation equations;
- `inducedVerticalComposition_eq_input`: equality of the entire `VerticalComposition K`, including
  identity, composition, unit/associativity laws, vertical pasting, source cells, and identity-map
  cells.

No second AWFS, arbitrary lifting operation, weakened coalgebra law, or additional reconciliation
premise is used.

## Comparison argument

Let `a` and `b` be coalgebras on `f : X ⟶ Y` and `g : Y ⟶ Z`, and put `h := f ≫ g`.  The first
ordinary square is `σ₁ = (1,g) : f ⟶ h`.  Its cofree transpose has middle component

```
m = a.str.right ≫ F.Z.map σ₁.
```

Counit naturality and the counit law of `a` show that `m ≫ p_h = g`, so `σ₂ = (m,1) : g ⟶ R h` is
a commutative square.  Cofree transposition gives cells from `a` to `cofree h` and from `b` to
`cofree (R h)`.  Their actual `V.vComp` pasting, followed by the reconstructed
`multiplicationHom`, gives `comparisonHom` from the input composite to `cofree h`.

Another counit-naturality calculation, now using the counit law of `b`, proves that composing this
comparison with the counit is the identity square.  Hence `cofree_hom_ext` identifies the
comparison with the transpose of the identity, whose underlying square is the input coalgebra
structure.  On the other hand, the right-unit law for reconstructed multiplication identifies the
forward second GKR square with `σ₂`, so the middle component of `comparisonHom` is exactly the
canonical GKR composite section.  Both structure squares have identity left component, and
`Arrow.hom_ext` therefore gives equality of the full structures.  Uniqueness of the identity
coalgebra follows immediately from its structure-square equation.

Exactly typed wrappers expose the identity and composite arrow indices.  They make all nested
vertical law fields direct rewrites by the binary and identity equalities.  Constructor
extensionality then yields the full `VerticalComposition K` equality; no `eqToHom` or heterogeneous
cast is used in this final step.

## Verification

Run `./replay-final.sh` from this directory.  It uses the required pinned Lean 4.37 driver,
records accepted-input and new-source hashes before and after, checks prohibited constructs and
line lengths, rebuilds the target and ordinary-import consumer without diagnostics, and audits the
axioms.

The final replay passed.  The target has 513 lines.  The consumer instantiates the identity-left
AWFS on `Type 0` and evaluates the full and bundled equalities at identity coalgebras on `PUnit`.
All audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

Final source SHA-256:

```
7f4dd20038df9f9a9a012e00c2cb7305b8405d2cdb2f9f5b8683b7f65ccedf2d  AlgebraicCoalgebraProp4RoundTrip.lean
0955b0a4c597ca3dc9cf05a3c42d6239a907bfad5f81c9782b9d0ebc5e95d4e8  Prop4CoalgebraRoundTripConsumer.lean
39a1111ae4d8b3ed01319fab23747f8683f964c1953e61d2672a14e7dcba88b1  Prop4CoalgebraRoundTripAudit.lean
```
