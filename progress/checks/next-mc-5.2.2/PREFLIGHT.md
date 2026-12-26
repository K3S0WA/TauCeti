# MC §5.2.2 preflight — path-object criterion

- **Base:** `96e01e121d6bd56d136dd72b24604d352b8621b9`.
- **Run:** Ultramath `smy49fzef`, two Kimi members, maximum reasoning, 400 steps each,
  720 minutes.
- **Direction A:** `verify-path-object-criterion`, `pr/path-object-criterion`; direct Quillen
  path-object/lifting argument and two-out-of-three.
- **Direction B:** `verify-path-object-criterion-alt`, `al/path-object-criterion`; general
  cylinder/opposite-category API route, with exact obstruction reporting if unavailable.

## Statement fidelity

The target concludes
`((fibrations M).inverseImage U).llp ≤ (weakEquivalences M).inverseImage U` under the two
right-lifted factorization systems. It retains: (i) `U(ψ X)` weak with `U(RX)` fibrant;
(ii) for every `α : X ⟶ Y`, a chosen `Rα` satisfying
`ψ X ≫ Rα = α ≫ ψ Y`; and (iii) a diagonal factorization `w ≫ p` with `U w` weak and
`U p` a fibration. The full source statement is Theorem 6.2 of
<https://arxiv.org/html/1710.11388v2>, citing HKRS Theorem 2.2.1. Its condition (ii) is a
commuting square, not just objectwise replacement. No functor laws, accessibility or local
presentability are added. A five-class corollary may use `exists_rightInduced_iff` but cannot
replace the acyclicity result.

## Availability

Local declaration and branch searches found no existing MC §5.2.2 proof or branch. Live
GitHub lexical searches at 2026-12-26T10:10:36Z returned zero open TauCeti PRs for
`path-object criterion` and zero open TauCetiRoadmap issues for `MC §5.2.2`, both with
`incomplete_results=false`; raw responses are `open-pr-search.json` and
`intention-search.json`. No public issue, claim or comment was created.

No accepted solution, coordinator replay, full verifier, external CI or publication is claimed
at launch. MC §4.2.3 remains next after this target.
