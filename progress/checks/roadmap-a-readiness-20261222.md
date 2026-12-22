# Roadmap A readiness under Luuk's 2026-12-22 rule

The new rule permits proof work to use our own proved, accepted and statement-checked results even
when unmerged. Pull requests remain unstacked. The following 16 waiting rows are **ready now**:
every target-local `Needs` item is in Mathlib, current Tau Ceti, or an accepted local result. This
matches Luuk's count. Other waiting rows need one of these new results or another still-missing
result and are not marked ready merely because their own prerequisites might become ready later.

Open-claim/PR checks remain mandatory at each proof start. Integration and publication are separate:
an unmerged dependency is recorded for repair and submission ordering, never silently included in a
`pr/` branch. WFS §2.1.1 and the old Smith theorem may be used for proofs but their packaging remains
blocked by #59133.

## Ready rows and unmerged results used

| Row | State | Accepted unmerged results used |
|---|---|---|
| AL §1.2.3 | ready | AL §1.2.1 equifier definitions and membership API. |
| AL §2.1.4 | ready | AL §2.1.3 filteredness/finality, `pr/inserter-finality` at `f551c70c98`. |
| AL §3.2.1 | ready | AL §5.1.1 and §5.1.2 inserter/equifier and (co)pointed algebra equivalences. |
| MC §1.2.1 | ready | MC §1.1.2 left/right derived-functor results. |
| MC §1.3.1 | ready | MC §1.1.1 and `al/bifibrant-derivability`, which supplies `LocalizerMorphism.Derives.isLeftDerivedFunctor₂_comp`. |
| MC §2.1.3 | ready | MC §1.1.2 and MC §2.1.1 Quillen-adjunction APIs. |
| MC §2.1.4 | ready | MC §1.1.1, §1.1.4 and §2.1.1. |
| MC §2.3.2 | ready | MC §1.1.4 homotopy/retract and localized-equivalence results. |
| MC §3.1.2 | ready | MC §3.1.1 homotopy-colimit universal property, `pr/homotopy-colimit`. |
| MC §3.1.3 | ready | MC §3.1.1, plus Mathlib derived-adjunction API. |
| MC §3.2.2 | ready | MC §3.1.1 for the homotopy-cocartesian definition itself. |
| MC §3.2.5 | ready | MC §1.1.1, §2.1.1 and §3.2.1 projective structures. |
| MC §4.1.1 | ready | WFS §3.2.1 and §3.2.2 accessible-WFS results. |
| MC §4.2.3 | ready | MC §4.2.1 solution-set condition, the old statement-checked Smith theorem MC §4.2.2, and WFS §1.1.1. Smith packaging remains blocked. |
| MC §4.2.4 | ready | MC §4.2.1, MC §4.2.2, MC §3.3.1 properness, and WFS §2.1.2. |
| MC §5.1.1 | ready | WFS §1.1.3 and §4.1.1 lifting along adjoints. |

Priority is AL §1.2.3 and AL §2.1.4 first, then AL §1.2.4/1.2.5, and MC §2.1.3, MC §3.1.2 and
MC §3.1.3. AL §1.2.3 is the first new target after integration.

## Waiting rows not currently ready

These remain waiting for the named new or future results, not for review of this rule change:

- AL §1.2.4/1.2.5: AL §1.2.3. AL §2.1.5: AL §2.1.4. AL §3.1.1: AL §1.2.5 and §2.1.4;
  AL §3.1.2: AL §3.1.1; AL §3.2.2: AL §3.2.1; AL §4.1.1: AL §1.2.5 and §2.1.5;
  AL §5.1.3: AL §3.2.1; AL §5.2.1/5.2.2: AL §1.2.5 and §2.1.4;
  AL §6.1.1: AL §1.2.4, §2.1.4, §3.1.1, §5.2.1 and §5.2.2;
  AL §6.2.1: AL §3.2.2 and §6.1.1; AL §6.2.2: AL §6.2.1.
- WFS §3.3.2: AL §5.1.3 and §6.1.1. WFS §4.1.2/4.1.3: WFS §3.3.2, AL §3.2.2 and
  AL §6.1.1. WFS §4.2.1: WFS §4.1.2/4.1.3; WFS §4.2.2: WFS §4.2.1;
  WFS §4.2.3: WFS §4.2.2; WFS §5.2.2: AL §5.1.3 and §6.1.1;
  WFS §5.2.3: WFS §3.3.2 and §5.2.2; WFS §5.3.1: WFS §4.1.2/4.1.3;
  WFS §5.3.2: WFS §3.3.2, §4.2.3 and §5.3.1.
- MC §2.2.1: MC §2.1.3; MC §2.2.2: MC §2.2.1; MC §2.4.1: MC §1.3.1;
  MC §3.1.4: MC §2.1.3 and §3.1.3; MC §3.1.5: MC §3.1.4;
  MC §3.2.3: MC §3.1.2, §3.1.4, §3.2.1 and §3.2.2; MC §3.2.4: MC §3.1.2 and §3.2.3;
  MC §3.2.6: MC §3.1.4; MC §3.2.7: MC §3.1.2 and §3.2.2–3.2.5;
  MC §3.3.2: MC §2.1.3, §3.2.3 and §3.2.4; MC §3.3.3: MC §3.1.2, §3.2.3, §3.2.4
  and §3.3.1; MC §3.3.4: MC §3.2.7 and §3.3.1–3.3.3; MC §3.3.5: MC §3.1.2 and §3.3.2.
- MC §4.1.2: MC §4.1.1. MC §4.1.3: AL §6.2.1/6.2.2 and MC §4.1.1/4.1.2.
  MC §4.3.2: AL §3.2.1 and MC §3.3.1/3.3.2/3.3.4 and §4.3.1.
  MC §5.1.2: MC §4.1.1 and §5.1.1 and WFS §4.2.3; MC §5.1.3: MC §5.1.1;
  MC §5.2.1: MC §5.1.2; MC §5.2.2: MC §5.1.1;
  MC §5.3.1: AL §5.2.1/5.2.2 and MC §5.1.2.
- MC §6.1.1: MC §4.1.1; MC §6.1.2: MC §5.1.2 and §6.1.1; MC §6.1.3: MC §5.1.3;
  MC §6.1.4: MC §6.1.2, §2.2.2 and §3.3.1; MC §6.2.1: MC §6.1.2;
  MC §6.2.2: MC §2.1.3, §3.1.4, §6.1.2 and §6.2.1; MC §6.2.3: MC §2.1.3, §3.1.1,
  §6.1.2 and §6.2.1; MC §6.2.4: MC §6.2.3; MC §6.2.5: MC §6.2.2–6.2.4;
  MC §6.2.6: MC §2.4.1 and §6.1.2.

The permanent collar/gluing exclusion is independent and does not reopen any of these A rows.
