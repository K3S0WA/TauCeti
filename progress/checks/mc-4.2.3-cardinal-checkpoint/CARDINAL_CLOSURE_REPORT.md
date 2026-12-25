# Direction A: closed-cardinal lifting-square bound and exact remaining obstruction

## Result and revision

Worktree `verify-transfinite-projective`, branch `pr/pseudo-generating-model`.
Clean committed head: `3173629fe944a862a87455eeeda4622992a4e9b3`.
Allocated base: `6f70fd1947ce2c1362e5d619283a45923d0f8ede`.
The seven-file diff is `+1409/-27`; the new increment is 155 lines.

This closes the former **algebraic** gap in the filtered right-lifting assembly. It does not
prove Proposition 9.9.3 or Simpson Theorem 9.9.7: Corollary 8.7.7 and the general hom-bound
Corollary 8.1.7 are still external inputs. No unrestricted PGM theorem is claimed.

## What the new code proves

### 1. A proved exponential closure

`Cardinal.power_succ_two_pow_le` in `Presentable/FilteredClosure.lean` proves, for
`mu ≤ lam` and `ℵ₀ ≤ lam`,

```
(Order.succ (2 ^ lam)) ^ mu ≤ Order.succ (2 ^ lam).
```

The helper `Cardinal.mk_functions_le_of_isRegular` bounds functions `A → κ.ord.ToType`.
Regularity and `HasCardinalLT A κ` put every function's range below a strict upper bound.
A surjection from the sigma type of functions into initial segments therefore bounds the whole
function type by `κ`. For `κ = (2 ^ lam)⁺`, each initial segment has cardinal at most `2 ^ lam`,
so its `mu`-fold power is at most `(2 ^ lam) ^ mu ≤ 2 ^ lam`.

This is the required `κ ^ μ ≤ κ` arithmetic at a cardinal that can be chosen for the eventual
existential theorem. It is not asserted for arbitrary regular `κ`.

### 2. Lifting-square smallness from hom bounds

`hasCardinalLT_liftingSquare` injects a lifting square into

```
Σ i : I.toSet, (i.val.left ⟶ g.left) × (i.val.right ⟶ g.right).
```

The commutativity proof is irrelevant for the cardinality estimate. Sigma and product closure
give `HasCardinalLT (LiftingSquare I g) κ` from `I.HasCardinalLT κ` and the two hom bounds.
`hasCardinalLT_liftingSquare_of_power_le` specializes this to hom bounds at `κ₂ ^ κ₁` and
`κ₂ ^ κ₁ ≤ κ₂`.

### 3. Assembled right-lifting presentation without `hSq`

`exists_rlp_closedPresentation_of_power_le` defines the old `hSq` from these bounds and returns

```
∃ J' (_ : SmallCategory J') (_ : IsCardinalFiltered J' κ₂)
  (q : ColimitPresentation J' X), ∀ j,
  I.rlp (q.diag.obj j).hom ∧ IsCardinalPresentable (q.diag.obj j) κ₂.
```

The proof reuses the checked `nextLift`, closed filtered subsets, `rlp_closedPresentation`, and
stage-presentability theorem. It does not rebuild their categorical arguments.

`exists_rlp_closedPresentation_succ_two_pow` takes `κ = (2 ^ lam)⁺`. It derives
`SharplyLT lam κ` by `succ_two_pow_of_le`, derives `κ ^ mu ≤ κ` by the new theorem, and leaves
only the two Corollary 8.1.7 hom bounds at `κ ^ mu` as explicit input. There is no `hSq` or
separate power-closure hypothesis in this specialized interface.

## Precise source/cardinality issue

The HAL source <https://hal.science/hal-00449826/document>, Corollary 8.1.7, is existential in
a base cardinal for the locally presentable category. After that base is chosen, it bounds
`Hom(U,X)` by `< κ ^ μ` for `U` μ-presentable and `X` κ-presentable. The displayed proof of
Lemma 9.9.1 then uses `< κ ^ μ ≤ κ`.

Two distinct facts are therefore needed:

1. the category-dependent general hom estimate (Corollary 8.1.7), and
2. exponential closure of the particular `κ`.

The second is now proved at `(2 ^ lam)⁺`. Arbitrary regular `κ` satisfying only `2 ^ μ < κ`
must not be silently given this closure; in `Type`, the hom-cardinality question is exactly an
exponential cardinal bound. The specialized theorem makes the corrected existential choice
explicit rather than claiming the unsupported arbitrary-`κ` statement.

I checked the existing strong-generator API as a possible proof of Corollary 8.1.7. It gives
`isCardinalPresentable C κ = P.colimitsCardinalClosure κ`, but that closure is inductive over
nested colimit presentations. Neither it nor the presentability API supplies the required
cardinality estimate for homs through those presentations. Proving Corollary 8.1.7 requires a
separate bounded-retract/presentation development; merely invoking essential smallness or
presentability does not prove it.

## Remaining mathematical inputs to Proposition 9.9.3

* Formalize Corollary 8.1.7 with its existential base cardinal and feed its hom bounds to
  `exists_rlp_closedPresentation_succ_two_pow`.
* Prove Corollary 8.7.7: filtered presentations of cellular maps by presentable cell complexes.
  The independent P1a work has raw concatenation/pruning progress but, at the checked state,
  still has no filtered small-subcomplex exhaustion theorem and no Corollary 8.7.7.

After those inputs, the existing Lemma 8.7.8, the new right-lifting presentation, and
`solutionSetConditionAt_of_exists_filtered_colimitPresentation` give the Smith route. The
cofibrant-source and PGM3–PGM6 hypotheses remain mandatory.

## Verification on the committed head

* Named `lake build --wfail` for all seven modules: PASS, 2782 jobs.
* Warning-fatal source replay of the two changed files: PASS.
* Actual TauCetiTools `long_lines.py` on both sources and the consumer: PASS.
* Conservative declaration spans: maxima 39 and 50 respectively.
* Exact-base `lake lint -- --base 6f70fd1947…`: PASS; 328 source declarations,
  48 documentation checks, 13 environment linters, no findings.
* Native LocalAxioms: 7 modules, 331 compiled declarations, zero violations.
* Ordinary-import consumer and axiom reports for every new theorem: PASS; only
  `propext`, `Classical.choice`, and `Quot.sound`.
* Clean worktree, `git diff --check`, and no `sorry`, new axioms, `native_decide`,
  metaprogramming, or `set_option`: PASS.

Logs: `checks/cardinal-scoped-lint.log`, `checks/cardinal-native-axioms.log`, and
`checks/cardinal-consumer.log`. No full verifier, push, PR, issue, or comment was run.
