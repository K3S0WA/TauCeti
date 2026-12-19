# WFS 5.1.4: coalgebra-side backward Prop4 checkpoint

## Status

**Completed:** a nonvacuous backward construction of the second-factor **monad** from a raw
first-factor comonad and the actual associative, unital vertical composition on its exact-arrow
coalgebras. This is new Prop4 mathematics, not a normalization theorem or a forward EM comparison.

**Not completed:** the central distributivity square/laws, assembly as `AlgebraicWFS`, the induced
coalgebra-double-category comparison, or the backward transport from an original object-identity
strictly-comonadic concrete double category. No AWFS or full WFS 5.1.4 recognition is claimed.

## Mathematical construction

The inputs are:

* `FactorizationComonad F`: `δ` and its three comonad equations on `F.lFun` with counit
  `F.copoint`; this is the strict raw source-normalized form, not an AWFS.
* `VerticalComposition K`: exact-arrow coalgebra identities and binary composition, their actual
  unit/associativity laws, vertical pasting of coalgebra cells, distinguished source cells, and
  identity cells. The unit/associativity statements use direct constructors, not overridable
  default fields.

For `f`, write `a_f = cofree f` and `b_f = cofree (R f)`. The actual input composition gives
`c_f = a_f ⋆ b_f`. The ordinary square `q_f : c_f.A ⟶ f` has components `(1, RRf)`. Define

```lean
multiplicationHom f := K.toComonad.adj.homEquiv c_f.toCoalgebra f q_f
```

and take its right component as the middle map `m_f : E(Rf) ⟶ Ef`. Cofreeness gives
`m_f ≫ Rf = RRf` without presupposing an algebra structure on `Rf`. Vertical pasting and the two
adjunction naturality formulas prove that these maps form
`multiplication : F.rFun ⋙ F.rFun ⟶ F.rFun`.

The two unit laws use the actual identity-composition laws, identity/source cells, and the cofree
map of the point. Associativity compares the two vertical-pasting paths around
`a_f ⋆ a_(Rf) ⋆ a_(RRf)`, transporting one along the actual vertical associativity law and then
applying universal uniqueness into a cofree coalgebra. Thus `toMonad : Monad (Arrow C)` packages
the reconstructed multiplication and all three monad laws.

## Exact remaining step

The present development does **not** prove the central square compatibility
`δ_f.right ≫ p_(Lf) = i_(Rf) ≫ m_f`, nor the distributivity equations `Δ_point`, `Δ_copoint`,
`Δ_μ`, and `Δ_δ`. These are required before a genuine `AlgebraicWFS` can be assembled. After that,
one must show that the induced forward coalgebra composition equals the input `V`, and transport
from the genuine vertical-arrow/square functor with object identity and an explicit strict
comonadic comparison over `Arrow C`; a mere EM equivalence is not enough. Prop5 normalization and
identity cells are not advertised as a substitute for these steps.

## Consumer and nonvacuity

`Prop4Consumer.lean` ordinarily imports the construction and the accepted coalgebra-only 5.1.3
sources. Its generic `ForwardAdapter.vertical` converts any existing forward coalgebra double
category to the exact new input (including identities, composition, associativity, pasting and
source cells), and specializes it to the identity-left AWFS on `Type 0`. It uses the reconstructed
natural multiplication, source-square equation, both unit laws, associativity, and the resulting
monad. The seven accepted coalgebra modules under `src/TauCeti/...` were rebuilt warning-fatally;
no same-named algebra double-category package is imported.

A discarded custom right-identity toy was not retained as a theorem: its raw elaboration errors
remain in `build-consumer-02.log`. The final consumer is the successful forward adapter, not that
toy.

## Final verification

Pinned toolchain: Lean 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`.
All final source builds used the prescribed `tauceti.py --repo ROOT lake env ...` wrapper with
`-DwarningAsError=true` and owned overlays only.

* `build-final-main.log`: empty (warning-fatal pass).
* `build-final-consumer.log`: empty (ordinary-import, warning-fatal pass).
* `build-final-audit.log`: axiom reports for core construction and consumer; every report contains
  only `propext`, `Classical.choice`, and `Quot.sound`.
* Final whole file + consumer + axiom audit was repeated after hashing; pre/post hashes match.
* No `sorry`, `admit`, `native_decide`, `set_option`, `nolint`, or new axiom appears in the three
  final sources. No canonical branch or programme tree was changed.

Final SHA256:

```text
eb1c3dda30fc854c92327670221e45f8dfc2ca7c57f5c2efcd66ca38bfd788ff  AlgebraicCoalgebraProp4.lean
26c4cb0f4a5ba92083684e639ed828eac086a1969d3f0d7e917bb431af136721  Prop4Consumer.lean
b0aa86ee3b4908cb073d5de49274f8624619d47abc48e902d858511d18bc8d37  Prop4Audit.lean
```
