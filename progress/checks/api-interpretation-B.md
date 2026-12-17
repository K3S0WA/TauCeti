# Independent API interpretation B

For fixed `i : A ⟶ B` with `I i`, both statements assert a small-at-`w` class `W₀ ≤ W` such that,
for every map `f : X ⟶ Y` of `W` and every commutative square `sq : i ⟶ f`, there are an
intermediate arrow `f' : X' ⟶ Y'` in `W₀` and square maps `a : i ⟶ f'`, `b : f' ⟶ f` with
`a ≫ b = sq`. In particular `f'` also lies in `W`.

The existential `W₀` is selected after `i` and `hi` but before `f` and `sq`, so it works for all
targets and squares at that source. The intermediate objects/arrow/proof and squares `a,b` come
after `sq` and may vary with `f` and `sq`. No uniqueness or functoriality is asserted.

`of` is the direct introduction of this unfolded per-source condition. `exists_solutionSet` merely
applies `h` to `i` and `hi`, returning the same existential package; it supplies no global selector
and invokes no choice principle. Neither declaration is circular or weaker than the definition.
They do not supply one `W₀` common to all `i`, an actual function `i ↦ W₀(i)`, or a canonical,
uniform or functorial factorization.
