# AL §2.1.3 target preflight — 2026-12-20

The bounded-ball swarm ended solved with two accepted local constructions, including a full clean
receipt for A. It is closed; no further Roadmap B work was started. Roadmap A is chosen from the
validated all-target queue, in merge order, not from `Suggested.lean` or a mistaken conclusion that
the old incomplete queue meant every target was blocked.

## Target and public inputs

Canonical target: **AccessibleLimits §2.1.3**. Prove that for an inserter object `(K, φ)`, the
category of inserter objects over it whose underlying object is κ-presentable is κ-filtered, and
that its projection to the canonical diagram of `K` is final (Positselski Props. 4.3–4.4).
Its prerequisites are §2.1.2 and Mathlib `Functor.Final`/`IsCardinalFiltered`.

- Tau Ceti upstream `tauceti/main`: `c56d11703a4ecee25d7a6158511799381da786a6`.
- Current canonical roadmap: `ff0b6189a0e4f9c942d1deb7135dc08b47f4ceea`; the complete
  AccessibleLimits README is unchanged from the inventory source `7aa8c96f`.
- Lean `4.38.0-rc1`, Mathlib `59eeb892afd065d2c2235b764388c2ea2f47e00b`.
- Current Mathlib `CategoryTheory/Inserter/Accessible.lean` supplies the presentability instance
  and `exists_Δ_of_pentagon` but explicitly leaves finality and κ-filteredness as TODOs. Those
  TODOs are the work to prove, not pre-existing coverage and not a reason to assume the main
  accessibility result (§2.1.4).

The required dependencies are therefore genuinely available publicly, and no locally checked but
unmerged module becomes a stacked dependency. There is no own earlier verification claim for this
finality theorem; earlier equifier and inserter products cover different targets.

## Ownership refresh

Fresh public search found no `inserter finality` open PR and no Inserter Intention. Two broad
`inserter` PR matches (#63348 and #63175) had actual file lists inspected: they change unrelated
algebraic-geometry and monoidal-category paths, not the inserter API. TauCetiRoadmap#7256 remains
open and assigned to K3S0WA, so it is ownership confirmation, not a collision. No new Intention,
PR, issue or public comment is being opened from this preflight.

Fresh read-only responses are in `.scratch/inserter-finality-audit/`; these are not a promise to
avoid all future changes. Recheck current upstream/declarations and open work at the actual
commit/receipt/publication gate.

## Local allocation and verification discipline

Two new ordinary branches are based on exact upstream `c56d11703a…`: `pr/inserter-finality` at
`../verify-inserter-finality` for the direct filteredness/finality proof and
`al/inserter-cofinality` at `../verify-inserter-cofinality` for an independent cone/cofinality
route. Neither is a pending public branch or a PR. Existing unfinished branches, receipts and
worktrees remain protected. The ongoing source variants must not become stacked on another
unmerged candidate.

The initial `df -h` reading had 89 GiB free. Only the first member may install matching Mathlib/Tau
caching at first; the second begins source-only until explicit coordinator clearance. Subsequent
replay can use the built matching tree, avoiding a second full cache as bounded-B proved effective.
No coordinator proof has been accepted yet.
