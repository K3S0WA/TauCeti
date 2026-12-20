# Coordinator review — AccessibleLimits §2.1.3, Direction B

## Result

Accepted as a second, independent local construction on 2026-12-20. Both directions of
`smxwd8rbz` are now checked and the swarm is ended solved. This document does **not** claim a
second fresh full scoped verifier receipt, a second production package, or external CI/review.
Direction A is the candidate with the full clean six-stage receipt; B supports the same target
mathematically and independently verifies the projection/finality result through cofinality and
structured-arrow connectedness.

## Exact candidate

- Branch/worktree: `al/inserter-cofinality`, `../verify-inserter-cofinality`.
- Base: `c56d11703a4ecee25d7a6158511799381da786a6`.
- Commit: `5ccdc13335c8ad3446d063fed53790c789649f7c`.
- Only change: `TauCeti/CategoryTheory/Inserter/Cofinality.lean`, 350 added lines, no deletions.
- SHA-256, equal in the member file, committed blob and coordinator archive:
  `68ca387c1110d13c36582f3bb615cfe398d9d4553cc11845778882bc72b5d355`.
- Worktree clean before and after replay. The coordinator archive is `inserter-cofinality.lean`.

## Mathematical audit

`canonicalProjection` projects presentable-underlying inserter-over objects into the canonical
presentable diagram, with public object/map equations and an actual faithful instance.
The hypothesis binders retain the whole order, cardinal, accessibility, presentability and chain
assumptions of the pentagon lemma; there is no additional `Fact`, inserter accessibility premise,
or dependence on the other conclusion. Finality is shown directly, not by assuming the target's
κ-filtered source category (called `isCardinalFiltered_Δ`) and not by invoking the supplied direct
route of m1.

The proof first constructs nonempty based lifts using the canonical presentable density diagram
and the existing private pentagon body. It then prepares each member of a κ-small based family
separately using `IsCardinalPresentable.exists_of_square`. `wideSpan` and canonical-colimit
factorization equalize the prepared data, and a single pentagon call returns a refinement whose
factorizations live in the canonical diagram itself. The required underlying inserter morphism
laws and canonical triangles are established explicitly. Nonempty joins make the diagram κ-filtered,
including empty families, while parallel-family coequalizers use faithfulness of the projection.

For finality, two structured-arrow lifts are first joined in the filtered `Under` category.
The two-element common refinement yields a genuine structured-object cospan, not arbitrary
isomorphisms or an unsupported global connector. Two zigzag edges therefore connect every pair
in the structured-arrow category. Together with the nonempty lift, `zigzag_isConnected` proves
`(canonicalProjection κ E).Final`. The corresponding public consumer gives exact `filtered` and
`final` goals and is accepted by the ordinary import path, without private theorem bodies.

Earlier awkward repetition of pentagon presentation was replaced by one common preparation;
placeholder, extra axiom, `native_decide`, custom option, new global Fact, compatibility alias and
proof-hole shortcuts remain absent. The existing `exists_Δ_of_pentagon` body is accessed through
`import all` only for proof use; no independent clone is introduced.

## Independent coordinator replay

The named module was rebuilt under a separate hash-pinned source root using the matching compiled
tree at `../verify-inserter-finality`, with no second full cache. Checks used the pinned wrapper
always with absolute file paths, never system Lean:

1. Exact committed-file warning-fatal replay — **PASS**;
   `inserter-cofinality-coordinator-replay.log`.
2. Named-module build from the coordinator source root with `-R` — **PASS**;
   `inserter-cofinality-coordinator-module.log`.
3. Ordinary public consumer for both class-valued target results — **PASS**;
   `inserter-cofinality-coordinator-consumer.log`.
4. Official native private-artifact checker — **20 declarations, zero violations**;
   `inserter-cofinality-coordinator-axioms.log`.

The initial coordinator script stopped before compiling because two destinations were supplied
to a single `cp` invocation. Correcting that setup call produced the actual proofs/checks above;
that failure was not attributed to the mathematical source. m2's many earlier compile failures
were not silently counted as passes; the final checked bytes above supersede them.

The rebuilt output is byte-identical to m2's independently reported output:

| Part | SHA-256 |
|---|---|
| `.ir` | `814980c200904a569764fc938fb538fe37d6526cabd89fb3f038f09d31bb3e8f` |
| `.ir.sig` | `b5a0acb162c008bcbe7edac2d43c874c712db94f1046f2202a6cc60fd0578d1f` |
| `.olean` | `bcbf6d325fcd7cf8d5ead1bc03055f828b6c58207c9d457a5e78d8c06d7e192e` |
| `.olean.private` | `faac2bd94a4ebc4a7782c3e0b411137e355af9c73850f83a5dd808b1c2b76672` |
| `.olean.server` | `376f282860101819162fc86080c8d8c3fd7379108f92698fdc95dba04fcd789c` |

Artifacts are under `inserter-cofinality-artifacts/`, with final hashes and both source worktree
statuses in `inserter-cofinality-coordinator-hashes.log`. m1's accepted source and receipt are
unchanged. Free disk is 25 GiB; no second cache or whole-library rebuild was installed.

## Remaining obligations

There is no fresh full scoped verifier receipt for B because its worktree has no independent full
cache and reuse permission restricts whole-library-cache duplication. Its compilation, ordinary
module build and actual private-artifact checks are not relabelled as a full clean verification
scope or publication. A future selection of a public candidate should use the independently
verified A branch or obtain the appropriate proper-cache verification, not stack two alternative
modules or promote A's receipt to B. Fresh claims/quality checks (including Q3/Q5) are still needed
before any public listing. No PR, issue, comment or external CI result is created here.
