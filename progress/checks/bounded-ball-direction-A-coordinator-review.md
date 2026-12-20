# Direction A coordinator review — five bounded radial lemmas

## Scope and verdict

The frozen repaired helper is **verified for Direction A's five obligations**, not a completed
bounded-ball manifold theorem or a full package receipt. Exact helper SHA-256:
`5aa02fdc0ca680896409e632e6826589900bc3c2df32d9baa6e47976d0b8964d`.

The original m1 bytes (`81e4c806…`) were rejected because the constructor-membership argument was
not proved. m1 could not continue after that rejection because its model budget had been spent;
that was not a mathematical refutation of the five statements. The coordinator tested the local
repair below, before/after hashing the frozen source and replaying independently:

```lean
exact (OpenPartialHomeomorph.univBall c r).map_source (by
      rw [OpenPartialHomeomorph.univBall_source c r]; exact mem_univ x)
```

No statement changed. There is no extra formula, weakened bound, arbitrary ambient extension,
full-space embedding, hidden assumption or new convenience lemma in that correction.

## What actually elaborated and proved

With `univBall_source` repaired, the entire fragment passes at the real Lean 4.38.0-rc1 /
Mathlib 59eeb892 pins, with `-DwarningAsError=true` and no emitted warnings. The exact source hash
before and after replay is above. This covers all five stated obligations:

1. `norm_coe_univBallToOpenBall`: the actual radius is `R * ‖x‖ / sqrt(1 + ‖x‖²)`;
2. the strict unit-ball threshold `‖c_R x‖ < 1 ↔ ‖x‖ < a`;
3. the unit-sphere threshold `‖c_R x‖ = 1 ↔ ‖x‖ = a`;
4. exact image of the parameter sphere in the bounded source;
5. exact `0≤t ↔ 1≤Rq/sqrt(1+q²)` for `q=a·exp(t)`.

The auxiliary identities `a*sqrt(R²−1)=1` and `a²(R²−1)=1`, the square/order comparison, the
radial surjectivity witness, and `le_mul_iff_one_le_right` with `Real.one_le_exp_iff` are used rather
than an opaque monotonicity axiom or invented arbitrary extension. The literal bounded source,
subtypes and `n=m+1` cases, including `m=0`, are preserved.

The fragment
`bounded-ball-direction-A-constructor-repair.lean` is retained for later full-module integration,
but remains a research/helper module, not a canonical `TauCeti/` contribution. Its comment records
the original member's source-only preparation; the coordinator followed that with the actual replay.

## Axiom and artifact distinction

A plain `#print axioms` run, preserved in `bounded-ball-direction-A-opaque-axiom-output.log`, names
`dist_nonneg'✝` in addition to the usual logical axioms. That name is **not a newly added custom
axiom in these scripts**. It reaches the repaired fragment through the same Euclidean norm and
existing bounded-ball APIs; ordinary `dist_nonneg`, `norm_nonneg` and `Real.norm_eq_abs` report only
`propext`, `Classical.choice`, `Quot.sound`. `import all` does not change the reporting.

The exact pinned `LocalAxioms.lean` implementation explains the distinction in its own comment:
the final private module-data part contains complete private declarations; earlier exported parts
can present hidden definitions as axioms, and inspecting only those causes false positives. With the
appropriate private artifact and the fast checker used by the scoped receipts, the repaired helper
passes: **23 compiled declarations, zero violations**. Its source before and after emission of
`.olean`, `.olean.private` and `.olean.server` is the same hash. All three artifact parts remained
under `.scratch` and were never overlaid on a canonical branch.

As an independent control, the same checker passed the existing `BallExterior` and `BicollarSide`
artifacts: **105 declarations, zero violations**, despite those same opaque/private-print names.
`bounded-ball-existing-private-audit.log` holds that output. A table-blind interpretation of the
#print output as a new mathematical axiom would therefore be wrong.

A separate stock recursive `lake exe axioms` invocation, scoped to the two existing modules, reached
`audit-driver: phase audit-import` but exceeded its 300-second foreground deadline, with no audit
verdict. Its short log is retained separately. That run counts as **uncompleted**, not as a pass nor
as a foundation failure. The full canonical scoped verifier and downstream axiom checks must follow
mere construction integration; the fragment diagnostics here are not a replacement for them.

## What remains

Direction B's inherited skeleton still requires the reported construction/import/subtype and
smoothness/wrapper repairs. The outstanding work is the complete assembly (including all six B
obligations), repeated full-module warning-fatal elaboration, real ordinary-import consumer checks,
the source's zero-slice/open-closed-ball/exterior and `1≤r<R` atlas formulas, the complete scoped
receipt, and exact public publication evidence. No completed 4.38 branch or receipt was altered and
nothing here was opened as a PR, issue, comment or SUBMISSIONS entry.
