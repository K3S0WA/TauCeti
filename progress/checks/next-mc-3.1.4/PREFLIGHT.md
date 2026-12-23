# ModelCategories §3.1.4 preflight — Quillen derived colimit and cofibrant resolutions

Canonical `ModelCategoryTheory/ModelCategories/README.md:307–311` has two required parts:

1. if `J ⥤ C` has a model structure `M_J` whose weak equivalences are the levelwise ones and for
   which `colim ⊣ const` is Quillen, establish the derived-adjunction hypothesis of §3.1.3;
2. prove a cocone `c` exhibits a homotopy colimit exactly when for some, equivalently every, weak
   equivalence `F' ⟶ F` with `F'` cofibrant in `M_J`, the induced map `colim F' ⟶ c.pt` is a weak
   equivalence.

Dependencies are accepted local §1.1.4, §2.1.3 and §3.1.3. `DerivedAdjunction.lean` supplies the
canonical total left/right derived functors, the derived adjunction, and compatible unit/counit;
`HomotopyDerivedColimits.lean` supplies the §3.1.3 characterization. Do not substitute the generic
§3.1.3 statement without proving the cofibrant-resolution equivalence, and do not replace the
required Quillen premise with a mere adjunction.

The canonical excerpt is `canonical-excerpt.md`. The current upstream pin is unchanged:
Lean 4.38.0-rc2, Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Current upstream main has no
implementation. Live `colimConstAdj Quillen` search returned zero with complete results; the three
broad homotopy-colimit/cofibrant hits are unrelated GeneralizedCohomology work. ReedyCategories
#8241 is not this ModelCategories target and does not collide. **#7256 does not yet name MC §3.1.4,
so it is explicitly named in LOG.md at launch for Claude to add at the next check.** Raw summary:
`api/live-search.json`.

## Base and directions

Base for both worktrees: `58ee9a43977108e1f4cb51986bedbbefb2424bb5`, containing newest upstream
main and accepted local §1.1.4, §2.1.3, §3.1.1–§3.1.3.

- Direction A: `../verify-homotopy-colimit-cofibrant`, branch
  `pr/homotopy-colimit-cofibrant`. Instantiate the canonical Quillen total left/right derived
  functors and derived adjunction, then use §3.1.3 and resolution squares to prove the cofibrant-
  replacement equivalence.
- Direction B: `../verify-homotopy-colimit-cofibrant-alt`, branch
  `al/homotopy-colimit-cofibrant`. Independently assemble the result using derived-functor
  uniqueness/absolute-composition and the universal homotopy-colimit property, avoiding a simple
  repetition of A's canonical derived-adjunction assembly.

Both must prove all of part 1 and the some/every cofibrant-resolution criterion in part 2, with a
meaningful consumer. Run named builds, warning-fatal replays, actual `long_lines.py`, exact-base
scoped lint, native LocalAxioms, principal axiom reports and a Q5 declaration-span audit (max 50).
Commit only TauCeti changes. No full verifier, push, PR, issue or comment is authorized. Disk after
allocation is 61 GiB free; the 15/10 GiB small-build start/floor rules apply. Zero accepted
solutions at launch.
