# Coordinator review — AccessibleLimits §2.1.6, Direction A

## Result

Accepted locally on 2026-12-21 as a complete direct proof of the universal property of inserters.
Ultramath run `smxx28ooc` member m1 has stopped with an accepted solution. Direction B remains
active, with explicit permission to reuse this route's matching compiled rc2 tree under the existing
disk and source-hash controls. This is not a full verifier receipt, external submission, PR, CI run
or review.

## Exact candidate

- Branch/worktree: `pr/inserter-universal-property`, `../verify-inserter-universal`.
- Base: `158368fae077f8a205ba5e719301c313f12b12de`.
- Commit: `2762dcd8dadca3b0a42af6e5da2f30e6a90cb398`.
- Only change: `TauCeti/CategoryTheory/Inserter/UniversalProperty.lean`, 104 added lines.
- Source SHA-256, identical in the submitted copy, committed blob and coordinator copy:
  `14ac8b32ab48bbb4eab33bccd14d11bb4281a80b749f233580b98dcf5b13c179`.
- Public consumer SHA-256: `f1a5a52ef4f0a8eed3b78e766e2a87ff0c57cb9745757fce8cb9443192ca321e`.
- One-commit patch SHA-256: `1be511bd791f36f309ec8e08bfa5b428b03ab26e0867605ffcd46c36079c1b38`;
  archived as `progress/patches/pr-inserter-universal-property.patch`.
- Pins: Lean `4.38.0-rc2`, Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
- Worktree clean before and after the coordinator replay.

## Statement and mathematical audit

The canonical source is `ModelCategoryTheory/AccessibleLimits/README.md:206–207`, cached roadmap
commit `ef656da7170baea893ca0641044504b6c0f326f9`. It asks for an equivalence between functors
`X ⥤ Inserter F G` and pairs of `H : X ⥤ K` with `H ⋙ F ⟶ H ⋙ G`. The declaration

```lean
CategoryTheory.Inserter.functorEquiv (F G) :
  (X ⥤ Inserter F G) ≃ (Σ H : X ⥤ K, H ⋙ F ⟶ H ⋙ G)
```

has exactly that shape, for arbitrary ordinary categories and with no accessibility, finality or
cardinal premise. It is a genuine type-level `Equiv`, not a one-way constructor or a full/faithful
embedding assertion.

The inverse `lift` sends an object to `(H.obj x, η.app x)` and an arbitrary map `f` to the inserter
morphism with underlying map `H.map f` and compatibility proof `η.naturality f`. Functoriality is
reduced by `Inserter.hom_ext` to `H.map_id` and `H.map_comp`. The forward map `toPair` is exactly
`J ⋙ proj F G` together with `Functor.whiskerLeft J (τ F G)`, so it exposes the canonical projection
and structure transformation rather than replacement data.

The pair/lift/pair inverse is definitional after Sigma elimination. For an arbitrary `J`,
`Functor.hext` proves reconstruction: object data are definitionally recovered, and arbitrary map
data are recovered using `heq_of_eq (Inserter.hom_ext rfl)`. Public computation lemmas and the
ordinary consumer cover projection/`τ` extraction, both inverse directions, an arbitrary lifted map,
its underlying `H.map f`, and the original `F.map`/`G.map` compatibility equation. There is no
`sorry`, new axiom, `native_decide`, forbidden option, hidden premise or compatibility alias.

## Independent coordinator checks

All Lean invocations used the pinned `tauceti.py --repo ../verify-inserter-universal` wrapper, never
system Lean. The source was copied into a separate coordinator review directory and hash-pinned
before and after replay.

1. Warning-fatal whole-file elaboration of the copied source — **PASS**.
2. Named-module compilation from that copy with `-R`, producing fresh coordinator artifacts —
   **PASS**. Both outcomes are recorded in `inserter-universal-a-coordinator-replay.log`.
3. Ordinary public consumer with warnings fatal — **PASS**;
   `inserter-universal-a-coordinator-consumer.log`. Its `LEAN_PATH` puts the coordinator artifact
   root first, and the executable is the private Lean 4.38.0-rc2 toolchain. All four axiom reports
   contain only `propext`, `Classical.choice`, `Quot.sound`.
4. Official native private-artifact checker on those fresh artifacts — **20 declarations, zero
   violations**; `inserter-universal-a-coordinator-axioms.log`. Checker SHA-256 is
   `3e202ca29e586b6c2d676c7c70fb125768d1fbc9cbd0c6b4e3b902eb64c111f7`.

An initial attempt to prepend the review artifact root outside `lake env` was reset by Lake; the
path guard stopped before elaborating the consumer. Setting the overlay inside the pinned
`lake env bash` corrected this setup issue. No candidate source was changed.

The exact one-line scope file and all three `.olean` parts were retained in the coordinator review.
Artifact hashes, final source hashes, worktree status and disk state are in
`inserter-universal-a-coordinator-hashes.log`. The fresh coordinator artifacts need not be
byte-identical to Lake's artifacts at a different output path; they were compiled and checked from
the same hash-pinned source here.

## Verification scope and remaining obligations

The member's exact-head build (1180 jobs), scoped lint/module-system checks and native artifact check
also passed. Its selected verifier receipt is archived as
`inserter-universal-a-member-selected-receipt.json`: `ok=true`, `complete=false`, `dirty=false`, with
the exact head/base/file and pins above. It is **lint-only**, not a complete verification receipt.
The member's enclosing `lake test` passed its native local-axioms phase and then failed the unscoped
module-system sweep on unrelated missing full-library `.olean` files; it is not counted as a test
pass. The candidate's own scoped module-system audit passed separately.

No full `verify` was run. The member documented that materializing another full rc2 build would risk
the hard disk floor; about 58 GiB remained free during this review. Acceptance therefore rests on
the independent exact-byte proof replay, ordinary public consumer, allowed axiom reports, native
private-artifact check and selected lint evidence above, not on a nonexistent full receipt. A future
public package still needs an appropriate full verification, fresh ownership/duplicate checks and an
honest complete Q1–Q5 quality block. Direction B requires its own independent replay; neither route
may inherit a future full receipt from the other without matching bytes and scope.
