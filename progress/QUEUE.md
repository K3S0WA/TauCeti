# Tau Ceti programme queue

Updated: 2026-12-17T10:02:10+00:00

Only Stage 1 is active. Later roadmap targets are deliberately not queued until Stage 2 is
explicitly authorized. States use the programme vocabulary.

| Roadmap target | State | Notes |
|---|---|---|
| WFS §1.1.1 | ready | Short generated lifting-class lemma; no external claim found. |
| MC §2.1.1 | ready | Left/right Quillen functors, Quillen adjunction, and both equivalent formulations. |
| WFS §2.1.1 | ready | Local proof only, **not for submission**: upstream PR #59133 covers this result as `hasSmallObjectArgument_of_isSmall`. Replace by upstream after it lands. |
| WFS §2.1.2 | waiting | Depends on local WFS §2.1.1; generated weak factorization system. |
| MC §4.2.1 | ready | Definition plus usable API and the accessible/accessibly embedded proposition. |
| MC §4.2.2 | waiting | Smith recognition; depends on WFS §2.1.1–§2.1.2 and MC §4.2.1. MC §4.1.4 is merged on this branch. |

External checks at setup: current upstream `main` searched locally; public upstream PR search found
#59133 for the small-object result and no result for the proposed Quillen/Smith declaration names;
public TauCetiRoadmap open-Intention search for `ModelCategoryTheory` returned no issues.
