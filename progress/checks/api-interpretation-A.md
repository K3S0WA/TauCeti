# Independent interpretation

Fix a morphism `i : A ⟶ B` satisfying `I i`. The common quantified statement says that **for this particular `i` (and its proof `hi`)**, there is a morphism property `W₀` such that:

1. `W₀.IsSmall.{w}`: the family of arrows satisfying `W₀` is small at universe `w`;
2. `W₀ ≤ W`: every arrow satisfying `W₀` also satisfies `W`; and
3. for **every** arrow `f : X ⟶ Y` satisfying `W f`, and for **every** commutative square `sq` from `i` to `f`, there exist an arrow `f' : X' ⟶ Y'` satisfying `W₀`, a square `a` from `i` to `f'`, and a square `b` from `f'` to `f`, such that the composite square `a ≫ b` is **equal to** `sq`.

Thus `W₀` is quantified before `f` and `sq`: one fixed small subfamily of `W` must work for all targets `f` in `W` and all squares from the fixed `i`. By contrast, `X'`, `Y'`, `f'`, its `W₀`-membership witness, `a`, and `b` are all existentially quantified after `sq`, so the entire factorization may depend on `f` and on the particular square (as well as on the earlier data). Different squares need not use the same intermediate arrow. There is no assertion that one `W₀` works uniformly for all arrows satisfying `I`.

For **`of`**, the hypothesis `h` says precisely that the preceding statement holds separately for every `i` satisfying `I`. Returning `h` therefore introduces exactly `SolutionSetConditionAt W I`; it adds neither an extra uniformity assertion nor a stronger factorization property. This is a direct, definition-level introduction rule, not a circular appeal to the lemma being proved.

For **`exists_solutionSet`**, one starts with the solution-set condition and a fixed `i` and `hi`. The result is exactly the same per-`i` statement, obtained by specializing/applying `h` to `i` and `hi`. The existential remains an existential: this declaration does not choose a definite `W₀`, define a global selector `i ↦ W₀`, or invoke a choice principle. The factorization witnesses likewise remain locally existential and square-dependent.

Neither declaration is weaker than the stated definition. The eliminator's name should not, however, be read as providing an actual global solution-set assignment. Uses requiring a single small family uniform across all `i`, a specified/computable representative, uniqueness, or naturality/compatibility of factorizations are not supported by these declarations alone. They also say nothing for `i` outside `I` or for target arrows outside `W`; those uses require further hypotheses.
