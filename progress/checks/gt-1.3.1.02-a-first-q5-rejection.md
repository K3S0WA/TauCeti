# GT1.3.1.02 Direction A — first Q5 rejection

Candidate `30676893acb33aa17d77d7299a119119b4837b8c` on `pr/excellent-triad` changes the existing
`Morse/Triad/Excellent.lean` by 451 added lines. Final source SHA-256 is
`405153ed22ad43cff7f790238b4a756feef879961693a0dab5925e23254bc3ad`.

Independent copied replay passed with warnings fatal, the **12,122-job** named build and the
ordinary public-import consumer. Official native LocalAxioms checking passed **19 compiled
declarations, zero violations**. All eight principal axiom reports contain only
propext/Classical.choice/Quot.sound. The interpolation and compactly supported interior
construction are mathematically coherent on source review.

The candidate was rejected on Q5 for three new declarations:

- `exists_initial_isTriadFunction`, lines 369–444: **76 lines**;
- `IsTriadFunction.exists_isTriadFunction_isMorseOn`, lines 476–605: **130 lines**;
- `exists_isTriadFunction_empty_isExcellent_of_boundary_eq_empty`, lines 620–680: **61 lines**.

The verdict requested private scalar-height/derivative, compact-critical-support/global-Morse and
empty-boundary chart-equivalence helpers, preserving every public statement. The pre-existing
upstream `exists_injOn_criticalPoints_of_finite` (53 lines) was explicitly excluded from the
rejection because it is outside this candidate's added-declaration scope.

m1 cannot continue because the swarm model budget is spent. B remains active on its Q5 repair.
Coordinator evidence is under `.scratch/coordinator-review-smxy5iqd9-m1/`. No full verifier or
external CI is claimed.
