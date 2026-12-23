# ModelCategories §3.1.2 preflight — invariance and uniqueness of homotopy colimits

Canonical `ModelCategoryTheory/ModelCategories/README.md:289–293` requires all of:

1. invariance of the §3.1.1 universal property when replacing a diagram by a levelwise weakly
   equivalent diagram and transporting the cocone;
2. invariance when composing the cocone with a weak equivalence out of its point;
3. two homotopy-colimit cocones with points `X` and `X'` determine an isomorphism between their
   localized objects `L X` and `L X'`, compatible with the cocones.

The only target-local dependency is §3.1.1. The canonical excerpt is saved as
`canonical-excerpt.md`. No additional homotopy-limit result is stated in §3.1.2 itself; adding
one is optional, not a substitute for these three clauses.

The accepted local §3.1.1 module is `TauCeti/CategoryTheory/Localization/HomotopyColimits.lean`.
It supplies `IsHomotopyColimitCocone`, `homotopyColimitMap`, `desc`, `desc_spec`, the explicit
localized-constant comparison, and transport between arbitrary localization choices. Its consumer
is `HomotopyColimitsConsumer.lean`.

## Upstream merge and duplicate check

Upstream advanced to `acc4df3b149481dc82c441d5709f5221ef8b31c3` during preflight and was merged
into `programme` as `51a5676c9f529878d9a8dce22d9cd0f0d9d1b4df`. Lean remains 4.38.0-rc2 and
Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`; `Quillen.lean` remains absent, so #63040 has
not merged and no namespace adaptation is due. The merged named build of `HomotopyColimits` and
`ModelStructureUniquenessConsumer` passed **4,292 jobs** (`api/merge-build.log`).

A coordinator statement initially misread local commit `8810d9f502` as upstream content. Direct
`git cat-file` and `git merge-base` checks establish that neither it nor `fdccdaf031` is on upstream
main, and `HomotopyColimits.lean` is absent there. Thus §3.1.1 is still a **local accepted unmerged
dependency**, and §3.1.2 is local programme-integration work with no independent PR packaging.
See `api/live-search.json` and MISTAKES.md entry 260.

Current upstream declaration search found no §3.1.2 implementation. Live open-PR search for
`IsHomotopyColimitCocone` returned zero with complete results. The three broad `homotopy colimit
invariance` hits are unrelated GeneralizedCohomology PRs #59127, #59134 and #59097. The only
Intention hit is our own #7256, which explicitly covers MC §3.1.2. Raw summary: `api/live-search.json`.

## Base and directions

Base for both worktrees: `51a5676c9f529878d9a8dce22d9cd0f0d9d1b4df`, containing newest upstream
main and the accepted local §3.1.1 dependency.

- Direction A: `../verify-homotopy-colimit-invariance`, branch
  `pr/homotopy-colimit-invariance`. Work directly with localized diagram isomorphisms and arbitrary
  localizations. Transport cocones along levelwise weak equivalences and weak equivalences out of
  their points, then construct the unique localized isomorphism with `desc`/`desc_spec` and prove
  both inverse equations.
- Direction B: `../verify-homotopy-colimit-invariance-alt`, branch
  `al/homotopy-colimit-invariance`. Independently canonicalize the localization and use the
  localizer-induced comparison/universal Hom bijections (Yoneda or an equivalent canonical-route
  argument) for invariance and uniqueness, avoiding Direction A's arbitrary-localization assembly.

Both must cover all three clauses with explicit compatibility, not merely an abstract existence
statement or a transport definition without the uniqueness proof. Include a meaningful consumer
with an actual levelwise weak-equivalence transport and two exhibited homotopy-colimit cocones.
Run named builds, warning-fatal replays, actual `long_lines.py`, exact-base scoped lint, native
LocalAxioms, principal axiom reports and a declaration-span audit. Commit only TauCeti changes.
No full verifier, push, PR, issue or comment is authorized. Disk after allocation is 67 GiB free;
the 15/10 GiB small-build start/floor rules apply. There are zero accepted solutions at launch.
