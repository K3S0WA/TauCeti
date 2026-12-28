# Quality pass — MC §4.1.3

Head: `069475bc8dbc2e8d2a01e14e9a74ad98a3d10fcc`
Base: `faf3eece0d7690dffb8f6237a79093751bc21b49`

- Q1 Mathlib duplicates: checked — Searched the exact public and private names and the lifting,
  accessible-RLP, and factorization statement patterns in pinned Mathlib
  `3b556f815b813d7d43e156c4ffc2c07abb413ce0`. No duplicate was found. The proof reuses
  `Types.PullbackObj`, `cospanCompIso`, `Functor.isCardinalAccessible_of_isLimit`,
  `rlp_llp_rlp`, and the existing two-out-of-three API rather than duplicating them.
- Q2 Tau Ceti duplicates, on main and open PRs: checked — Ran `git grep` for every public main
  name and for `liftingComparisonFunctor` and `surjective_liftingComparison_iff` on upstream
  `4deea3d41f597524d7b6cdd6b61674423567a762`; searched the integrated tree by statement as well.
  GitHub open-PR API searches for `isAccessibleCategory_weakEquivalences`,
  `isAccessibleCategory_fibrations`, `isAccessibleCategory_trivialFibrations`, and
  `surjective_liftingComparison OR liftingComparisonFunctor` each returned `total_count=0`.
  The broader preflight searches for accessible combinatorial model categories and accessible
  trivial fibrations also returned zero. `Category/Cat/Generating.lean` proves a different,
  concrete surjectivity/lifting statement and is not a duplicate.
- Q3 Hypotheses: declined — Every declaration is covered below. Hypotheses were weakened where
  the proof allowed it; declined items identify exactly what remains unjustified by a
  counterexample, rather than claiming necessity.
  - checked — `liftingSource`, `liftingTarget`, `liftingTarget_obj_condition`,
    `liftingComparison`, `liftingComparison_app_fst`, `liftingComparison_app_snd`: only the
    category structure used to state the constructions and equations is assumed.
  - checked — `liftingComparisonFunctor`, `liftingComparisonFunctor_obj_left`,
    `liftingComparisonFunctor_obj_right`, `liftingComparisonFunctor_obj_hom`: no additional
    hypotheses; their object and map formulas use only the given arrow and category.
  - checked — `surjective_liftingComparison_iff`: no additional hypotheses. Both directions use
    precisely the commutative-square data in `HasLiftingProperty`.
  - checked — `liftingTargetLeft`, `liftingTargetRight`, `liftingTargetCone`,
    `isLimitLiftingTargetCone`: no additional hypotheses; evaluation and the explicit type
    pullback need no completeness assumption.
  - declined — `isCardinalAccessible_liftingTarget`: `Fact κ.IsRegular` is required to state
    cardinal accessibility; `IsCardinalAccessibleCategory C κ` supplies accessibility of the two
    arrow projections; presentability of `i.left` and `i.right` supplies exactly the four
    covariant hom-functor accessibility instances. No minimality counterexamples are claimed for
    dropping the latter three instances.
  - declined — `isCardinalAccessible_liftingComparisonFunctor`: the regular cardinal, accessible
    category, and two endpoint-presentability instances are retained for the source and target
    arguments above. No additional hypothesis occurs and no minimality counterexample is claimed.
  - declined — `isAccessible_liftingComparisonFunctor`: this was weakened from local
    presentability to `IsAccessibleCategory`. That single instance supplies both a common
    accessible cardinal and presentability of every object; no minimality counterexample is
    claimed for removing it.
  - checked — `typeSurjections_inverseImage_liftingComparisonFunctor` and
    `iInf_typeSurjections_inverseImage_liftingComparisonFunctor`: the equalities need no
    smallness or accessibility hypotheses. In particular, the intersection membership argument
    is valid for an arbitrary `I`; smallness is introduced only by the next theorem.
  - declined — `isAccessibleCategory_rlp_and_isClosedUnderCardinalFilteredColimits`: this was
    weakened to `IsAccessibleCategory C`. That instance is required by the preimage/intersection
    theorems, and `I.IsSmall` is required for the explicitly small intersection. No
    counterexample is claimed showing that every large `I` has a nonaccessible right class.
  - declined — `weakEquivalence_iff_trivialFibration_rFun`: the full model-category hypothesis
    was removed. `CategoryWithCofibrations` is needed for `trivialCofibrations` and the first
    factor's weak-equivalence membership; `CategoryWithFibrations` is needed for the
    factorization and `trivialFibrations`; `CategoryWithWeakEquivalences` is needed for both weak
    classes; `HasTwoOutOfThreeProperty` is used in the forward cancellation. No counterexample
    without two-out-of-three is supplied.
  - declined — `weakEquivalences_objectPropertyArrow_eq_inverseImage_rFun`: the same four class
    hypotheses are used through the preceding pointwise criterion; there are no further
    hypotheses and no new counterexample claim.
  - checked — `fibrations_eq_rlp` and `trivialFibrations_eq_rlp`: `ModelCategory` and the two
    `IsSmall` instances occur in the type of `IsCombinatorialModel C I J`; `h` supplies exactly
    the generation equations being eliminated. No extra hypotheses are present.
  - checked — `isAccessibleCategory_fibrations_and_isClosedUnderCardinalFilteredColimits`,
    `isAccessibleCategory_trivialFibrations_and_isClosedUnderCardinalFilteredColimits`, and
    `isAccessibleCategory_weakEquivalences_and_isClosedUnderCardinalFilteredColimits`: the model
    structure and both small-generator instances are forced by `h`; local presentability comes
    from `h` and supplies accessibility. The weak-equivalence proof additionally uses only the
    chosen accessible factorization already constructed from `h`. No hidden properness,
    generator, cell-complex, or Reedy hypotheses occur.
- Q4 Section variables: checked — Inspected all 28 declaration signatures. Every section
  variable is used; the weakened factorization section has exactly its three class structures
  and two-out-of-three. The `Category.{w} C` choice is used by the `Type w` hom presentation and
  is instantiated successfully at `Type w` by the ordinary-import consumer.
- Q5 Proofs of at most 50 lines: checked — Ran the actual `declaration_spans.py` after the final
  amendment: 28 library declarations, maximum span 34; 13 consumer declarations/instances,
  maximum span 18. Ran the actual `long_lines.py` on both files: no output. The library has 387
  lines and every proof is below the limit.
