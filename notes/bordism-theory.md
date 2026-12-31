# Unoriented bordism as a homology theory: state on 31 December 2026

Tangential bordism roadmap, 3.3 (B2.3) and 2.6 (B1.4). All branches are local, one commit each on the base named. The bases with several parents are local merges (`…-base`), which are not pushed. Main is 9a5cc9ccf8.

| Branch (`claude/…`) | Commit | Needs | Proves |
|---|---|---|---|
| bordism-compact-support | 78bd67ef69 | rel-bordism-group | classes and relations of 𝔑ₙ(X), 𝔑ₙ(X, A) come from compact subsets; direct limits over directed unions |
| bordism-pair-isomorphism | f6c62aa6c3 | rel-bordism-exact | five lemma for maps of pairs; homotopy equivalences and homeomorphisms of pairs |
| bordism-zero | e15fae99d0 | bordism-group | 𝔑₀(X) is free over ℤ/2 on the path components; 𝔑₀ of a path-connected space is ℤ/2 |
| bordism-subcomplexes | 9faba7030d | rel-bordism-mayer-vietoris, bordism-pair-isomorphism | excision for two subcomplexes; Mayer–Vietoris for every pair of subsets with excision |
| bordism-disjoint-union | c6dc63acbf | bordism-compact-support, bordism-pair-isomorphism, rel-bordism-excision, rel-bordism-triple | disjoint unions go to direct sums, any index type |
| rel-bordism-zero | 6eaf606000 | rel-bordism-exact, bordism-zero | 𝔑₀(X, A) is free on the path components that do not meet A |
| rel-bordism-small | b429d9976e | rel-bordism-group, bordism-group-small | 𝔑ₙ(X, A) is small in the universe of X; independence of the universe of the manifolds |
| homology-theory-nonnegative | e1431167d4 | unreduced-homology | functors in degrees n ≥ 0 with the axioms extend by zero to an unreduced homology theory |
| unoriented-bordism-theory | 7b6ea192b9 | bordism-disjoint-union, bordism-subcomplexes, homology-theory-nonnegative | unoriented bordism is an unreduced homology theory on CW pairs |

## Remarks

- Mayer–Vietoris on `claude/rel-bordism-mayer-vietoris` assumes that the interiors cover. `claude/bordism-subcomplexes` changes the hypothesis to bijectivity of the excision homomorphism. The two can be merged into one before the first is proposed.
- The component of a class at one member of a disjoint union is found by excision, not by restricting manifolds, so no new geometry is needed.

## Existing elsewhere

The library quantum-topology has unoriented cobordism groups of a space, an unoriented cobordism ring with classes of real projective spaces and hypersurfaces, and for oriented manifolds a count of points in dimension zero with locally constant weights. A search of its declarations by keyword found none of the statements above. No file of it was used.

## Open, with ideas

- A theory with values in `AddCommGrpCat.{u}`: replace the groups by their models from smallness (`Shrink`), transported along `Shrink` isomorphisms. Needs that a homology theory is carried along natural isomorphisms.
- Coefficients: the value on a point in degree zero is ℤ/2, by `BordismGroup.zeroEquivZMod` and `unorientedBordismTheoryAbsoluteEquiv`. The graded group is not computed.
- Comparison with singular homology by the fundamental class; Atiyah–Hirzebruch spectral sequence.
- Arbitrary pairs: comparison with CW approximation and the mapping cone convention.
- The same for bordism with a tangential structure; the proofs of additivity, excision for subcomplexes and extension by zero do not use that the manifolds are unoriented.
