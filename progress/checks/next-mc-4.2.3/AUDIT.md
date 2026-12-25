# MC §4.2.3 readiness audit

- Canonical roadmap `2301c1f8cd05c1bf9fef1d89bfe6b9055fe5f007`, section 4.2.3, preserves the
  pseudo-generating statement and Needs. `Suggested.lean` has no fixed declaration for this target.
- Original source: Carlos Simpson, *Homotopy Theory of Higher Categories*, HAL
  `hal-00449826`, Theorem 9.9.7. PGM2 requires the domains of arrows in both `I` and `K` to be
  cofibrant. The square has cellular horizontal maps and an `inj(I)` right vertical map.
- The roadmap proof route also uses Corollary 8.7.7, Lemma 8.7.8 and Lemma 9.9.1. Focused local
  searches found no cell-presentation or lifting-approximation implementations; these are real
  prerequisites, not available citations.
- Newest fetched upstream `5d07c806703200990c3b7c9d464524d2cb4528f6` has no target file or
  pseudo-generating/Simpson model declaration.
- `api/open-pr-pseudo-generating.json`: 0, `incomplete_results=false`.
- `api/open-pr-smith-pseudo.json`: 0, `incomplete_results=false`.
- `api/open-pr-simpson-model.json`: seven unrelated reverse-mathematics/statistics results,
  `incomplete_results=false`; no Tau Ceti model-category candidate.
- `api/intentions-modelcategories-4-2-3.json`: only #7256, `incomplete_results=false`; its body
  explicitly lists Part ModelCategories §4.2.3. This is our claim, not a collision.
- Public #66090 and #66097 cover prerequisites and block independent packaging. No submission
  branch, push, issue, PR or comment is authorized. ReedyCategories #8241 and TauCetiRoadmap #285
  remain excluded.
