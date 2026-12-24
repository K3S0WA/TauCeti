# ModelCategories §3.2.7 — Direction B

## Deliverable

- Worktree: `/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-homotopy-cartesian-alt`
- Branch: `al/homotopy-cartesian`
- Exact base: `8b1166b32e28407fae29e1a4ffc22de989b47a20`
- Final clean head: `7d2007d330310d350db499a73a5600d475545fb3`
- Full patch: `homotopy-cartesian.patch`
- Scope: eight TauCeti files, 2,034 additions and no deletions; every file is below 1,250 lines.

The eight files are `HomotopyDerivedLimits.lean` and `HomotopyLimitInvariance.lean` under
`TauCeti/CategoryTheory/Localization`, and `DerivedLimits.lean`, `Injective/Cospan.lean`,
`HomotopyCartesian.lean`, `FibrantCospanGluing.lean`, `HomotopyCartesianPasting.lean`, and
`HomotopyCartesianConsumer.lean` under `TauCeti/AlgebraicTopology/ModelCategory`.

## Mathematical construction

This is an independent homotopy-limit proof, not the opposite-category transport used by
Direction A. It constructs the direct derived-limit comparison and invariance API, transports a
model structure to cospans, proves that cospan fibrancy is exactly object fibrancy plus fibration
legs, and installs the right-Quillen limit/constant adjunction. Fibrant pullbacks are resolved by
actual cospan limits through the genuine left-opposite `spanCone`.

Horizontal pasting resolves the terminal square, factors the left bottom map as a trivial
cofibration followed by a fibration, and forms left and outer fibrant cospans. Ordinary pullback
pasting is `cR.pasteHoriz cL.flip`, whiskered by `walkingSpanOpEquiv.functor`. The pasted-lift
calculation identifies the actual outer initial map with the left initial map followed by the
pasting isomorphism. Fibrant-cospan gluing uses naturality of the right derived unit and concludes
for the actual `lim.map`.

## Principal public results

- `IsFibrantPullback.isHomotopyCartesian`
- `isHomotopyCartesian_iff_of_weakEquivalence`
- `isHomotopyCartesian_transpose` and `isHomotopyCartesian_transpose_iff`
- `isHomotopyCartesian_of_weakEquivalence_horizontal` and `_vertical`
- `weakEquivalence_top_of_isHomotopyCartesian` and `weakEquivalence_left_of_isHomotopyCartesian`
- `HorizontalRectangle.isHomotopyCartesian_left_iff_composite`
- `HorizontalRectangle.isHomotopyCartesian_composite_of_left`
- `HorizontalRectangle.isHomotopyCartesian_left_of_composite`
- `weakEquivalence_lim_map_of_fibrant`, with conclusion `WeakEquivalence (lim.map τ)`
- `Injective.isFibrant_cospan_iff`, giving the explicit object/fibration characterization

Their exact signatures are printed in `logs/public-api.log`. No Direction A opposite-category
theorem or later properness result is used.

## Ordinary-import consumers

`HomotopyCartesianConsumer.lean` publicly imports the implementation and contains:

1. `terminal_isHomotopyCartesian_of_fibrantPullback`, backed by `id_isFibrantPullback`;
2. `id_transpose_roundTrip_and_isHomotopyCartesian`;
3. `isHomotopyCartesian_transpose_iff_of_weakEquivalence`, applied to the actual
   `transposeFunctor.map φ` for an arbitrary square weak equivalence `φ`;
4. `weakEquivalence_lim_map_terminalLegCospanMap`, for an arbitrary weak equivalence between
   fibrant objects, with `terminalLegCospan`, `terminalLegCospanMap`, and
   `isFibrant_terminalLegCospan` supplying explicit fibrant objects and fibration legs.

## Verification on the final clean head

- Named eight-module `lake build --wfail`: passed, 4,550 jobs (`logs/final-named-build.log`).
- All eight independent `lean -DwarningAsError=true` source replays: passed with empty logs.
- Exact-base scoped lint against `8b1166b…`: passed; eight modules and 220 declarations
  (`logs/scoped-lint-2.log`).
- Actual `long_lines.py`: passed (`logs/final-long-lines.log`).
- Conservative declaration spans: maximum 39 lines (`logs/final-declaration-spans.log`).
- Native LocalAxioms: 221 compiled declarations, zero violations (`logs/native-axioms.log`).
- Ordinary-import signatures and principal axioms: 23 reports, each using only `propext`,
  `Classical.choice`, and `Quot.sound` (`logs/public-api.log`).
- Focused `isModule`: all eight modules opted in (`logs/module-system-focused.log`).
- Clean TauCeti-only diff, forbidden-construct scan, `git diff --check`, exact file hashes, and
  disk readings are in `logs/final-state.log`; 23 GiB remained free.

No full verifier, external CI, or GitHub operation was run, as required.
