# Coordinator review — AccessibleLimits §2.1.3, Direction A

## Result

Accepted locally on 2026-12-20. This is a complete direct proof of the target and a clean scoped
local receipt, not an external submission, PR, CI run or review. m1 stopped; m2 was left running
with explicit permission to compile its independent cofinality route against the same matching
build tree rather than install a second cache.

## Exact candidate

- Branch/worktree: `pr/inserter-finality`, `../verify-inserter-finality`.
- Base: `c56d11703a4ecee25d7a6158511799381da786a6`.
- Commit: `f551c70c98bd52131550639f9a3863fa70c86df5`.
- Only change: `TauCeti/CategoryTheory/Inserter/Accessible.lean`, 306 added lines, no deletions.
- Source SHA-256: `f1758140c5550ea0c740df00cc4abb7fd3c051a709cd7926fef09d6a80d4fd73`.
- Clean worktree before and after coordinator replay; current HEAD unchanged.

## Statement and proof audit

`presentableProjection` projects the presentable-underlying inserter-over category onto the
canonical presentable diagram of `E.obj`.
`isCardinalFiltered_costructuredArrow` proves its source is κ-filtered, and
`final_presentableProjection` proves that projection is final. Their hypotheses are precisely the
pentagon's: regular κ, accessible K/functors, F preserving κ-presentable objects, and Λ with its
order, cardinality and colimit conditions. There is no hidden `Fact` about Λ and no assumption of
full inserter accessibility (§2.1.4).

The `exists_common_pentagon` family handles empty index sets via `Option ι`; density factorizes
maps in the presentable canonical diagram, `wideSpan` and presentable colimit factorization align
the family, and the existing `exists_Δ_of_pentagon` supplies the inserter object and equations.
Joins and equalization of κ-small parallel families give filteredness, not mere ordinary
filteredness. Nonempty lifts and `ULift Bool` then provide the exact conditions used by
`Functor.final_of_exists_of_isFiltered`. The projection and underlying computations use public
object-property/costructured-arrow APIs, not disguised definitional shortcuts.

The old private pentagon body requires `import all Mathlib.CategoryTheory.Inserter.Accessible`
for proof access. It was reused rather than duplicated. Public declarations expand the relevant
public types, so the ordinary consumer does not need that private body. There is no new axiom,
`native_decide`, forbidden option, sorry, invented global instance or categorical alias.

## Coordinator checks

- Direct warning-fatal replay of the exact committed source — **PASS**;
  `inserter-finality-a-coordinator-replay.log`.
- Ordinary-import consumer using both target theorems — **PASS**;
  `inserter-finality-a-coordinator-consumer.log`. The public target and consumer axiom reports
  contain only `propext`, `Classical.choice`, `Quot.sound`.
- Official native private-artifact check — **21 declarations, zero violations**;
  `inserter-finality-a-coordinator-axioms.log`.
- Fresh clean full verifier as background job `jmxwg03df`, exit **0**:
  `inserter-finality-a-coordinator-verify.log` and `inserter-finality-a-coordinator-receipt.json`.

Receipt `f551c70c98bd-20261220T225343-nt2a1ms3`: `ok=true`, `complete=true`, `dirty=false`,
precisely this head/base and single file; Lean `4.38.0-rc1`, Mathlib `59eeb892`; cache-mathlib,
cache-tauceti, build, test (21 declarations, zero violations; 77,852 modules opted in) and lint
all pass. Full CI's transitive and downstream checks remain external, not inferred from the local
scoped receipt.

The first coordinator consumer step mistakenly used a member-relative path after changing to the
assigned repository and failed before other verification. That log is retained; the absolute path
was then used successfully. Earlier generic runtime completion notices did not refer to the final
verifier; acceptance was made only after the actual coordinator job produced the receipt above.
Final hashes/source/worktree/disk are in `inserter-finality-a-coordinator-final.log`.

## Remaining independent evidence and packaging gates

m2's independent 244-line cofinality draft is not thereby accepted and has not been concatenated
with this route's helper names. It was explicitly authorized to use this cache under df/hash
controls; the coordinator will replay its exact candidate bytes separately. No duplicate package
or second full cache is being created.

No current-main duplicate was found in the source audit: `Inserter/Limits.lean` is the only relevant
upstream Tau Ceti module at the preflight base, and Mathlib's TODO expressly leaves this projection
and κ-filtered source unfinished. Exact open-PR and Intention searches and the two broad PR file
lists used before allocation are recorded in `inserter-finality-preflight.md`. Recheck them again
before any publication branch. Quality-pass Q3 counterexamples and Q5's per-proof length review
are **not certified by this coordinator review**; they must be completed or honestly marked
`declined` before a public listing. The receipt alone is not a completed full PR quality block.
