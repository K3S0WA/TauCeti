# Local and upstream comparison record

Checked before writing declarations:

- Roadmap `ModelCategoryTheory/AccessibleLimits`, snapshot `ba84cfd`, README
  §1.2.1 and Suggested.lean line 28: the single defining formula is exactly
  `fun X ↦ φ.app X = ψ.app X`. The README also requires a joint version but
  does not prescribe its Lean name or index representation.
- Pinned Mathlib source `Mathlib/CategoryTheory/ObjectProperty/Basic.lean`
  defines `ObjectProperty C` as `C → Prop`.
- Pinned Mathlib `ObjectProperty/FullSubcategory.lean` supplies the object
  structure, `homMk`, inclusion `ι`, and their computational lemmas. We use
  these directly rather than defining another full-subcategory type.
- Pinned Mathlib `NatTrans.Equifibered` is a cartesian-square property of a
  natural transformation, unrelated to equifying two transformations.
  `Subfunctor.equalizer` concerns Type-valued subfunctors, not this object
  property. Searches for equifiers/equalizers of functors found no matching
  declaration.
- TauCeti source searches for `equifier` found only `NatTrans.Equifibered`
  mentions and no candidate definition. Local all-history `git log -S'equifier'`
  found no implementation; the grep hit `c8ce5e1dee` was only a commit-message
  search for a different accessible-colimit result.
- `tauceti.py check isCardinalAccessibleCategory_equifier` reported zero live
  worker claims, zero open Intentions naming ModelCategoryTheory, zero open
  PRs naming the declaration, and zero declarations with that name on local
  TauCeti main `b31dc62b2a`. Its sole Roadmap-labelled PR #61541 is the
  unrelated recognition theorem. This checker was read-only; no issue, claim,
  comment, or PR was created.
- Web searches for TauCeti/Mathlib equifier implementations returned no
  matching code. Local pinned source and local current-upstream ref remain the
  primary evidence used for the definitions.

Source revisions at inspection: programme HEAD `4b67352ec5296c616d50b55b5bfb21e6b4f4b13b`;
local `tauceti/main` `b31dc62b2a489c8c1f7904e3002eea3556927c88`. No checkout,
reference, or main source was modified.

## Live primary-source confirmation

Direct GitHub API reads on 2026-12-17 confirmed:

- [`commits/main`](https://api.github.com/repos/TauCetiProject/TauCeti/commits/main)
  returned exactly `b31dc62b2a489c8c1f7904e3002eea3556927c88`, matching the
  locally searched upstream ref.
- [Open TauCeti PR search for `equifier`](https://api.github.com/search/issues?q=equifier+repo%3ATauCetiProject%2FTauCeti+is%3Apr+is%3Aopen),
  the corresponding plural search, and the `AccessibleLimits` search each
  returned `total_count: 0`.
- [Open TauCetiRoadmap issue search for `equifier`](https://api.github.com/search/issues?q=equifier+repo%3ATauCetiProject%2FTauCetiRoadmap+is%3Aissue+is%3Aopen)
  and the open `[Intention]` search for `ModelCategoryTheory` each returned
  `total_count: 0`.

The local content search covered pinned Mathlib's full tree, including the
category-of-categories limit modules, not just declaration-name lookups. No
existing equifier or equalizer-of-functors object-property definition was
found. This is duplicate evidence, not a claim that no unindexed code exists.
