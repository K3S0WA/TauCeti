# ModelCategories §4.3.1 preflight — 2026-12-22T00:07Z

Canonical `ModelCategoryTheory/ModelCategories/README.md:585–597` asks for local finite
presentability of `Cat`, finite presentability of categories with finitely many objects and
morphisms, and explicit instances for the empty category, point, two-point discrete category,
arrow, parallel pair, and two-object category with one isomorphism between its objects. The proof
route uses filtered colimits on objects/morphisms, finite composable-pair limits, and the arrow as a
strong generator.

Current upstream is `6126d8b4e2adda5ea6204123aea00939e34c7212`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. No relevant ModelCategory, Presentable or Cat source
changed from the preceding base, and the new generic category diffs introduce no presentability
declaration. Pinned Mathlib supplies `CategoryTheory/Category/Cat/Colimit.lean` and
`IsCardinalLocallyPresentable.iff_exists_isStrongGenerator` in `Presentable/StrongGenerator.lean:159`,
plus `IsLocallyFinitelyPresentable` and `IsFinitelyPresentable`. No existing Cat presentability
result was found.

Exact open-PR searches for locally finitely presentable Cat returned zero. Searches naming
`IsCardinalLocallyPresentable` or `IsFinitelyPresentable` returned only #59133. Its current statement
concerns symmetric spectra, and its eight files are simplicial/spectral plus generic smallness and
small-object modules, not this Cat result. Exact §4.3.1 and ModelCategoryTheory/Cat Intention
searches returned zero; the broader small-categories wording finds only own #7256, not a collision.

Allocated clean worktrees at the exact base with canonical shared packages:

- Direction A: `pr/cat-presentability`, `../verify-cat-presentability`;
- Direction B: `al/cat-presentability`, `../verify-cat-presentability-alt`.

Direction A attacks direct filtered-colimit factorization and finite graph/category presentations.
Direction B independently investigates strong-generator/nerve/accessibility APIs and an alternate
presentation of finite categories. Both must produce local finite presentability, the general finite
category result and every named finite example, not only a strong generator or conditional helper.
Ordinary public-import consumers, class-valued instances, no anonymous examples, and the 50-line Q5
limit are required. Disk at allocation is 32 GiB, above the 15/10 GiB gates. Launch follows now.
