# AccessibleLimits §1.2.5 Direction B — first scoped-lint rejection

Candidate `da6ab9eed56d0be5fbb641bfa2082c35b2671800` on `al/joint-equifier-accessible`, based on
`6da77fdf97384897616e6454a0b798707bab1f26`, adds only the 214-line
`TauCeti/CategoryTheory/Presentable/JointEquifierAccessible.lean`, SHA-256
`4d6ba772169d5947de990f90c2ee648bdf9efa20c70f6dcf276dcfca414c58cf`.

The mathematical statement and independent construction passed review. The candidate preserves an
arbitrary `HasCardinalLT ι κ` family and only source-functor presentability, uses packed `NatTrans.pi'`
only for selected §1.2.3 factorization, directly identifies the joint equifier with its own
`cardinalInd`, and supplies accessibility, the exact presentability iff, and both inclusion
instances without ordinary §1.2.4 transport.

Independent checks passed:

- actual TauCetiTools `long_lines.py` and exact-byte warning-fatal replay;
- the **2,798-job** named build;
- the arbitrary-family ordinary consumer covering both presentability directions, both preservation
  results, and Unit identity non-vacuity;
- six allowlisted principal axiom reports and native LocalAxioms on **13 declarations, zero violations**.

The independent exact-base scoped lint nevertheless failed on a genuine candidate issue:

```text
unusedArguments _private...isCardinalAccessible_pi': 1 unused argument:
  argument 9: [CategoryTheory.HasCardinalFilteredColimits K κ]
```

Local sources, import checks, headers, and the other 13 environment linters completed; this is not a
harness failure. The complete output is `al-1.2.5-b-first-scoped-lint.log`.

The verdict requested removal of that unused private-helper binder and adjustment of its call(s),
with no public statement or proof-content change, followed by a fresh commit and reruns of the
focused build, consumer, line checker, native check, and exact-base scoped lint. m2 continues once;
Direction A remains active. This is a style rejection, not acceptance or a mathematical
counterexample. No full verifier or external CI is claimed. Rejected at 2026-12-22T21:31:56Z.
