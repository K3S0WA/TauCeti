# Duplicate-search record — AL §1.2.2

Base worktree: `34717bf9936696cdc95558b57506b4ada9bb72b6`; canonical AL source hash before this work: `a82461d0f961e1f3f5e88d7e5a1537a1ad4ba8a00603ff66d10181649cdb7027`. Pinned Mathlib: `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`; toolchain: Lean `4.37.0`.

## Q1 — current Mathlib

Searched the pinned source under `Mathlib/CategoryTheory` for `equifier`, `equify`, component-equality closure, `IsClosedUnderColimitsOfShape`/`IsClosedUnderLimitsOfShape` near natural transformations, and exact proposed names. No declaration for the object property `fun X ↦ φ.app X = ψ.app X` or its three closure statements was found. The similarly named `NatTrans.Equifibered`, ordinary limit equalizers, and inserter constructions have different meanings.

The canonical APIs actually reused are:

- `ObjectProperty.IsClosedUnderIsomorphisms`, `ObjectProperty.IsClosedUnderColimitsOfShape`, and `ObjectProperty.IsClosedUnderLimitsOfShape`;
- `ObjectProperty.ColimitOfShape`/`LimitOfShape` and their `isColimit`/`isLimit` and `prop_diag_obj` fields;
- `isColimitOfPreserves`/`isLimitOfPreserves`, `IsColimit.hom_ext`/`IsLimit.hom_ext`;
- `NatTrans.naturality` with orientation `F.map f ≫ φ.app Y = φ.app X ≫ G.map f`;
- automatic `IsIso`/`Epi` for `F.map e.hom`;
- `Functor.const_obj_obj` solely to expose the co/cone point in a naturality square.

A Ceramic public-web search for `site:github.com/leanprover-community/mathlib4 equifier "IsClosedUnder"` returned zero results. GitHub issue/PR search `repo:leanprover-community/mathlib4 is:pr equifier` returned two results, #44766 and #45980; their titles/bodies concern accessibility of algebras/inserters and do not implement the single-equifier object-property closure lemmas. No exact upstream implementation was found.

## Q2 — Tau Ceti main, history, open work

- Current `TauCeti/` search for the exact new names and for equifier closure/preservation content returned no matches. The canonical file has §1.2.1 only and explicitly deferred these closure results.
- `git log --all -- TauCeti/CategoryTheory/Presentable/Equifier.lean` showed only `49d708d3d2 feat: define equifiers of natural transformations`. Exact `-S` searches for the new names returned no history match. A broader expensive `-G` history search timed out and was stopped; it was not counted as evidence.
- An exact-name/content search of other `.ultramath` work and progress notes returned no competing implementation.
- Fetching `https://raw.githubusercontent.com/TauCetiProject/TauCeti/main/TauCeti/CategoryTheory/Presentable/Equifier.lean` returned `404: Not Found`, consistent with the local accepted target commit not yet being upstream main. It establishes only that this path was absent upstream at query time, not that no differently named implementation could exist.
- GitHub issue/PR search `repo:TauCetiProject/TauCeti is:pr equifier` returned exactly one result, closed #59460. Its body discusses §1.1.1 and lists §§1.2.1–1.2.3 equifier definition/closure/factorization as future prerequisites; it is not an implementation of this target. No open equifier PR appeared in that search.
- A Ceramic search for `site:github.com/TauCetiProject/TauCeti "mem_equifier_of_isColimit" OR "equifier_isClosedUnder"` returned zero results.

The unfiltered open-PR API response was large and paginated (15 pages); it was not treated as a complete content search. The repository's focused GitHub PR search above is the evidence used for the open-PR conclusion.

Conclusion: no same-content current/upstream/history/open-work implementation was found, so this is not marked `TAKEN BY OTHERS`. This is a bounded duplicate search, not a proof of nonexistence under every possible unrelated name.
