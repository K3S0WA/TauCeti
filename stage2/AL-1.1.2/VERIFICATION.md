# AccessibleLimits §1.1.2 — proof and checks

## Result and statement audit

`AccessibleLimits.lean` proves the complete two-clause roadmap statement for regular
`lam, kap : Cardinal.{w}` with `hlk : lam ≤ kap`:

1. independently, every `C` with `IsCardinalAccessibleCategory C lam` has
   `HasColimitsOfShape lam.ord.ToType C`;
2. independently, every `F` with `F.IsCardinalAccessible lam` preserves colimits over every
   `J` with `Category J`, `EssentiallySmall.{w} J`, and `IsCardinalFiltered J kap`, and also has
   `PreservesColimitsOfShape lam.ord.ToType F`.

There is no accessibility or colimit-existence hypothesis on the functor's source or target in
clause 2. `J` has arbitrary object and morphism universes; `EssentiallySmall.{w}` is the scope of
Mathlib's public accessible-functor API. The chain shape is the ordinal/index type
`lam.ord.ToType`, not a category of presentable objects. Both regularity facts and `lam ≤ kap`
are explicit.

An initial draft put the two clauses under a shared accessible-source-category assumption. That
was weaker than the independent functor assertion in the roadmap, so the final declaration uses
independent universally quantified clauses. Pinned elaboration and the axiom audit were rerun
after this correction.

Source checked: TauCetiRoadmap `ModelCategoryTheory/AccessibleLimits/README.md`, §1.1.2, at
roadmap tree `31023413b8c2dd147468a0c4dfd04459b97d769c` (README blob
`c5cd9d26b70041a8c771e857f8a575156cfee8a9`). Its Suggested.lean has no §1.1.2 signature.

## Proof in words

Mathlib already has `IsCardinalFiltered κ.ord.ToType κ` for regular `κ`; its proof uses
`isCardinalFiltered_preorder` and regularity/cofinality. Hence no new directed-poset construction
is needed.

* Existence is `HasCardinalFilteredColimits.hasColimitsOfShape C lam lam.ord.ToType`, using the
  `HasCardinalFilteredColimits C lam` parent of `IsCardinalAccessibleCategory C lam`.
* Chain preservation is `F.preservesColimitsOfShape_of_isCardinalAccessible lam lam.ord.ToType`.
* For `kap`-filtered preservation, `Functor.isCardinalAccessible_of_le F hlk` upgrades
  `F.IsCardinalAccessible lam` to `F.IsCardinalAccessible kap`. Its library proof internally uses
  `IsCardinalFiltered.of_le`, i.e. that a `kap`-filtered category is `lam`-filtered. Then
  `preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall kap J` gives the result in
  the stated universe scope.

The bundled example instantiates both clauses at `Type w` and `𝟭 (Type w)` for arbitrary regular
`lam ≤ kap`. The locally-presentable instance for types supplies accessibility, and the identity
accessible-functor instance supplies the functor hypothesis.

## Local verification actually run

From the main checkout, without modifying it or its dependencies:

```text
python3 .skill/tauceti-contribute/scripts/tauceti.py lake env lean \
  .ultramath/smxrox4pk/m1/AccessibleLimits.lean
```

Result: exit 0, no diagnostics (`elaboration.log`). The same command reports pinned Lean 4.37.0,
commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`.

`Audit.lean` is the final source followed by `#print` and `#print axioms` for the target. It was
checked with the identical pinned command. `audit.log` prints the full independent-clause
statement and exactly:

```text
[propext, Classical.choice, Quot.sound]
```

Thus the target uses no `sorry`, new axiom, `native_decide`, `set_option`, unsafe/meta declaration,
or unapproved axiom. A token scan and a 100-character line check were also run. The proof is 8
lines long. No repository build, test, lint, module-system run, CI run, commit, merge, push, or
dependency rebuild was performed.

## Quality pass

- **Q1 Mathlib duplicates: checked.** Searched the pinned Mathlib source (revision
  `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`) for ordinal chain-colimit and accessible-functor
  corollaries. Found and reused the three general component results above, not a declaration with
  the full independent-clause roadmap content. No renamed copy of a Mathlib lemma is introduced.
- **Q2 Tau Ceti duplicates: checked.** Searched the current programme tree and `tauceti/main`
  (commit `8e0c5c98c373868ba8b1426b4bba29228d2af29d`) by content and name; no hit. Public open-PR
  searches for `AccessibleLimits`, ordinal/accessibility terms, and the declaration name found no
  TauCeti candidate. A broader Mathlib search found #45983; the changed-file patches of #45983,
  #45982 and the earlier inserter-series PRs were inspected, with no full §1.1.2 corollary found.
  These were targeted public PR searches, not an exhaustive diff audit of every open PR.
- **Q3 Hypotheses: checked.** Both regularity facts are needed to state the cardinal-filtered and
  accessibility classes. The category and functor structures are likewise needed to state the
  clauses. Removing `hlk` is false: on sets, `X ↦ X^ℕ` is `ℵ₁`-accessible but not
  `ℵ₀`-accessible; its failure on the filtered diagram of finite subsets of `ℕ` is witnessed by the
  sequence `n ↦ n`, which has infinite rather than finite range. Removing
  `IsCardinalAccessibleCategory C lam` is false at `lam = ℵ₀` for `C = ℕ` as a preorder: the
  ordinal chain equivalent to the identity on `ℕ` has no colimit because `ℕ` has no greatest
  element. Removing `F.IsCardinalAccessible lam` is false at `lam = kap = ℵ₀` for the same power
  functor on sets. The latter two counterexamples leave all other respective hypotheses in place.
- **Q4 Section variables: checked.** There are no ambient declaration variables. The full
  `#print` in `audit.log` confirms that no source/target accessibility instance leaks into the
  functor clause.
- **Q5 Proof length: checked.** The target proof is below 50 lines and directly uses public
  general APIs; there is no specialized helper construction to split out.
