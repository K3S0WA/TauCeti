# Tau Ceti programme queue

Updated: 2026-12-17T10:22:32+00:00

Only Stage 1 is active. Later roadmap targets are deliberately not queued until Stage 2 is
explicitly authorized. States use the programme vocabulary. `in progress` includes code-complete
items awaiting independent statement interpretation or final repository checks.

| Roadmap target | State | Notes |
|---|---|---|
| WFS §1.1.1 | in progress | `llp_rlp_le_llp_rlp`; direct elaboration and module build passed; statement check pending. |
| MC §2.1.1 | in progress | Both functor classes, adjunction class and all equivalences accepted after referee checks; build passed; statement check pending. |
| WFS §2.1.1 | in progress | Local proof only, **not for submission**: upstream PR #59133 covers this as `hasSmallObjectArgument_of_isSmall`. Build passed; replace by upstream after it lands. |
| WFS §2.1.2 | in progress | General theorem from `HasSmallObjectArgument`; roadmap form follows from WFS §2.1.1. Build passed; statement check pending. |
| MC §4.2.1 | in progress | Definition, small-class/source-antitone API and accessible proposition. Build passed; statement check pending. |
| MC §4.2.2 | ready | Smith recognition. All Stage 1 dependencies now have compiled local proofs; this is the next proof batch. MC §4.1.4 is merged on this branch. |

## Current run

Independent statement-interpretation run `smxresaiq`: two members, no roadmap text, covering all
declarations above. After it, review any differences, run scoped repository checks, and start the
Smith batch.

External checks at setup: current upstream `main` searched locally; public upstream PR search found
#59133 for the small-object result and no result for the proposed Quillen/Smith declaration names;
public TauCetiRoadmap open-Intention search for `ModelCategoryTheory` returned no issues.
