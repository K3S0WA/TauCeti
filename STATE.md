# Stage 2 recovery state — 2026-12-17T14:12:07+00:00

## Rules and history

- `progress/RULES.md` and `progress/MISTAKES.md` on `programme` are authoritative for Stage 2.
  Five reminder series are active. Stage 2 ordering starts with Smith, then follows the roadmap.
- Corrected remote model-category-recognition at `ec0f25b7` was merged to `programme` at
  `0dcfbf8767`; do not edit that separate branch. Its hypotheses are weaker than the old local version.

## Active first batch `smxrn12e9`

- `stage2/prerequisites/CoproductSaturation.lean` builds with pinned Lean and repository style checks.
  It supplies monotone-step and eventually-constant-functor coproduct saturation without the old
  eqToHom chain. Direction A is independently polishing it as a standalone replacement.
- Direction B is using `../repo-wip/stage1/MC-4.2.2/m2/Smith.lean` and corrected recognition to
  produce a named Smith model structure, all class lemmas including trivial (co)fibrations and
  fibrations, then the exact existence corollary. No old CoproductSaturation section or extra
  coproduct hypothesis is permitted.
- Both are unaccepted. No Smith declaration is on `programme` yet. Do not build or switch branches
  in the main checkout while the run is active.

## Next recovery actions

1. Judge A and B independently by exact declarations, kernel output, allowed axioms, API docs and
   Section 3 named-data rule. Accept no existence-only substitute or new coproduct assumption.
2. Put coproduct lemma in its own commit; Smith in another. Copy any revised member file into wip
   before committing to programme. Stage 1's local WFS §2.1.1 remains not for submission.
3. If two formulations fail, write progress/HELP.md with the words proof, compiling sorry-outline
   and failures; do not repeat tactic repairs endlessly or restart identical runs.
