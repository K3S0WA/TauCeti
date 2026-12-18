# WFS §3.2.1: independent witness-reuse candidate (m2)

## Outcome and files

Complete, sorry-free candidate with focused verification at the actual checkout. Nothing was
integrated into canonical Tau Ceti source, no PR/issue/comment was opened, and no CI result is
claimed.

Judge correction: the first submission's unused lifting-proof binder `hp` is now `_hp` at line
108, with no theorem or proof-term change. The candidate and ordinary downstream checks pass after
that correction (`logs/25-judge-correction-checks.log`), as does the complete axiom audit
(`logs/26-judge-correction-axioms.log`). These logs supersede logs 22–24 for the final source.

- Canonical reusable candidate path:
  `TauCeti/CategoryTheory/MorphismProperty/AccessibleWFS.lean`
- Separate ordinary-import consumer/non-vacuity checks: `Checks.lean`
- Statement, hidden-binder and axiom commands: `Audit.lean`
- Exact verification and audit output: `logs/`

## Exact definition and public API

The definition is precisely

```lean
def IsAccessibleWFS (L R : MorphismProperty C) : Prop :=
  IsLocallyPresentable.{w} C ∧ IsWeakFactorizationSystem L R ∧
    ∃ h : FunctorialFactorizationData L R, h.Z.IsAccessible.{w}
```

`IsAccessibleWFS.of` introduces all three conjuncts;
`of_factorizationData` additionally accepts a named `F` and `F.Z.IsAccessible`. Eliminators are
`isLocallyPresentable`, `isWeakFactorizationSystem`, and `exists_factorizationData`.
Existence is consumable through the named noncomputable `h.factorizationData`, with
`factorizationData_Z_isAccessible` proving accessibility of that actual middle functor.
`ordinaryFactorizationData` exposes ordinary `FactorizationData L R`; `hasFactorization`
exposes its proposition-level counterpart. `Audit.lean` checks these public signatures, and
`Checks.lean` consumes them downstream and evaluates an ordinary factorization equation.

## Q1–Q5

- **Q1 Content duplicates: checked.** At local checkout `114a52225e2a9e277d3aa97110e3f10218fa42d9`,
  `TauCeti/` has no `IsAccessibleWFS`, `isAccessibleWFS`, or identity-left declaration. Pinned
  Mathlib (`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`) has the WFS class, factorization data,
  and generic accessibility results reused here, but no accessible-WFS predicate or
  isomorphisms/top WFS duplicate. Existing Tau Ceti small-object WFS and accessible `F.Z`
  theorems are prerequisites, not duplicates; this candidate deliberately does not add the later
  `isAccessibleWFS_of_isSmall`. See `logs/18-duplicate-audit.log`.
  A source archive of upstream main `29f3df25f8ea30b06c34d3f8eeb97136f1b83b55` also has no
  target declaration or identity-left development (`logs/10-upstream-audit.log`). Read-only
  GitHub open-PR searches for `IsAccessibleWFS`, `isAccessibleWFS_of_isSmall`, and the
  descriptive phrase returned zero hits at their timestamps (`logs/17-open-pr-audit.log`). This
  is a snapshot, not a permanent claim.
- **Q2 Source fidelity and hidden binders: checked.** Roadmap §3.2.1 and GKR Definition 2.4,
  pp. 5–6, require local presentability and a functorial realization whose underlying
  middle-object functor `E : M² → M` is accessible. The body above also agrees literally with
  `Suggested.lean`, apart from renaming its local witness binder only in the constructors.
  `#print`/`#check @...` in `logs/26-judge-correction-axioms.log` show only `{C}`, `[Category C]`,
  `L`, `R`
  and the universe `w`: no regular-cardinal or smallness premise, extra factorization data,
  monad/coalgebra coherence, or alternate accessibility target. The existential proof is exactly
  on `h.Z`, not `lFun`, `rFun`, or another endofunctor.
- **Q3 Hypotheses: declined — structural side conditions retained without invented
  counterexamples.** In `isAccessibleWFS_isomorphisms_top`, `[IsLocallyPresentable.{w} C]` is
  required by the target's first conjunct and supplies Mathlib's `IsAccessibleCategory` premise
  for the existing `Arrow.leftFunc` accessibility instance. No counterexample is manufactured
  for removing this structural condition. `[Category C]` is needed to state every generic
  declaration. Constructor inputs `hC`, `hWFS`, and the factorization witness/accessibility proof
  construct precisely the target conjuncts; they were not weakened or hidden as typeclasses.
  The identity-left WFS itself has only the category premise needed to state it. No other
  hypothesis was introduced.
- **Q4 Genuine non-vacuity: checked.** `identityLeftFactorizationData` is a named construction
  with `Z = Arrow.leftFunc`, `i = 𝟙`, `p = Arrow.leftToRight`.
  `isWeakFactorizationSystem_isomorphisms_top` reuses Mathlib's `IsWeakFactorizationSystem.mk'`
  and the generic lifting property of a left isomorphism.
  `isAccessibleWFS_isomorphisms_top` then supplies the existing accessibility instance for the
  actual `Z`. On `Type 0`, `Checks.lean` proves this accessible-WFS statement, proves that
  `boolToUnit : Bool ⟶ PUnit` is not an isomorphism, and computes its middle object `Bool`, first
  factor `𝟙 Bool`, second factor `boolToUnit`, and composite by `rfl`/the public `fac_app`.
  Independently it proves `(⊤, ⊤)` is not a WFS on types: the `llp` equation would give
  `boolToUnit` a lift against itself in the square with identity horizontal maps, impossible at
  both booleans. Thus the valid `(isomorphisms, ⊤)` development is not the invalid top/top proof.
- **Q5 Public APIs and proof size: checked.** The named construction and named WFS precede the
  short accessible-WFS result. All three conjuncts and the existential witness have public
  introduction/elimination, with an actual chosen `F`, its `F.Z` theorem, and consumable ordinary
  factorization data. A separate module imports the candidate directly (no `import all`) and
  exercises these interfaces. The candidate is 136 lines; its longest proof is 11 lines, and the
  separate top/top counterexample is 13 lines. Every public declaration has a docstring, no line
  exceeds 100 columns, and there are no private parallel helper declarations.

## Verification record

All proof checks used `python3 .skill/tauceti-contribute/scripts/tauceti.py` and pinned Lean
4.37.0, not system Lean 4.33.1.

1. Cache prerequisites: bare system `lake exe cache get` failed while parsing the pinned Mathlib
   Lakefile (`logs/02-cache-lake-exe.log`), so it is not counted as verification. The pinned retry
   succeeded: no downloads, 9,211 files already decompressed
   (`logs/03-cache-pinned-lake-exe.log`). The required second command,
   `... lake env bash scripts/lake-cache-get.sh .`, succeeded with verified incremental artifacts
   (`logs/04-cache-tauceti.log`).
2. The first candidate imports found no current `Factorization.olean` (`logs/05-candidate.log`).
   A targeted build then compiled only that project module and verified the artifact; it did not
   start hundreds of unrelated modules (`logs/06-build-factorization.log`).
3. Final focused candidate compilation and separate-import checks, both with
   `-DwarningAsError=true`, exited 0 (`logs/25-judge-correction-checks.log`). Lean's overlay
   needed the sibling `Factorization` artifacts, including Lean 4.37 sidecars; these were copied
   read-only from the same checkout's build output into this member's own overlay. Logs 22–24 are
   retained as pre-correction runs; final source hashes and static assertions are in log 27.
4. Final `#check`, `#print`, and `#print axioms` commands exited 0
   (`logs/26-judge-correction-axioms.log`). Every one of the 16 public declarations reports
   exactly the allowed set `propext`, `Classical.choice`, `Quot.sound`.
5. Static source checks found no over-100-column line and no forbidden implementation command.
   The sole `axiom` token in the candidate is the ordinary English phrase `factorization axiom`
   in a docstring, not a declaration (`logs/20-static-source-audit.log`). Free space stayed at
   47–48 GiB, above the required 20 GiB.

Earlier failures are retained, not relabelled as successes: missing local instances/direct `Z`
inference (`logs/07-candidate.log`), a local structure syntax error (`logs/08-candidate.log`),
incomplete import-overlay roots (`logs/11-downstream-checks.log` and `logs/12`), the missing
`.olean.server` sidecar (`logs/13`), and initially wrong concrete-category identifiers
(`logs/14`). Their corrected states are the final logs above. The direct inference attempts were
replaced by the elementary local proof that `⊤` is retract-closed and by passing the existing
`Arrow.leftFunc` accessibility instance explicitly. No global fallback instance was declared.
The original first tee had a bad relative log path; the same missing-artifact state is preserved
verbatim in `logs/05-candidate.log`.

## Scope and checkout discrepancies

Verification intentionally used the actual checkout, which advanced during this run from
`147beec2a2e320d4628d6dc6eeb1fe18763b9c3d` to
`114a52225e2a9e277d3aa97110e3f10218fa42d9`; final successful logs record the latter. This is not
the coordinator-stated `3777c6a468d492b6097421881649945511866ae7`; read-only ancestry comparison
is in `logs/21-checkout-comparison.log`. Upstream-main duplicate checking independently used the
GitHub snapshot `29f3df25...`. No compilation claim is made at either of those different commits
or after a future integration. The local §3.1.x `Factorization` and `Realization` content was
left untouched.

No full `lake build --iofail`, `lake test`, `lake lint`, external CI, or PR-scoped verifier was
run. Canonical source remained tracked-clean; only mandated Lake/cache artifacts and this member
subtree were written. PR-scoped verification after canonical integration remains the
coordinator's responsibility.
