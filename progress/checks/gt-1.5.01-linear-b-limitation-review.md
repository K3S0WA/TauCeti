# Corrected GT1.5.01 Direction B — interface countermodel and point-core result

Head `40cddb13bcd4323c872ecdba9fdbee359fb4340c` on `al/tubular-uniqueness-linear`, base
`4439b07132087ce79efeeea6c9398909eb6a6baf`, adds four modules (936 lines). It is accepted as a
precise bare-interface countermodel plus a genuine point-core positive theorem, not as an
arbitrary-base GT1.5.01 solution.

The modified topology adds exactly one isolated point to the real line while retaining old opens.
Identity and reflection on `(-1,1)` satisfy every tubular field, including radial continuity, but
every faithful fibrewise-linear comparison fixes that unique point and is therefore the identity.
The corrected endpoint law then reduces to identity at one end and negation at the other, so the
intermediate value theorem contradicts slice injectivity and zero-section preservation. This shows
that the bare topological interface cannot imply general uniqueness; it does not refute the smooth
vector-bundle theorem.

`FiberwiseLinearHomeomorph` and `TubularIsotopyLinearComparison` retain explicit data and the exact
inverse-precomposition law `Φ H_1 = g`. The point-core theorem computes `Df.trans Dg.symm`, uses
the disc theorem, and obtains open embeddings on every slice by invariance of domain. The ordinary
identity/reflection consumers exhibit exactly reflection as comparison.

Independent replay of all four sources against the 924-module/5,544-part closure passed
warning-fatal; named build passed **11,384 jobs**, native LocalAxioms passed **183 declarations,
zero violations**, and private-aware principal axiom reports contain only
propext/Classical.choice/Quot.sound. The ordinary view's `dist_nonneg'✝` is hidden implementation,
not an added axiom. All 90 added declarations have maximum span 49 and maximum proof measure 44,
with nothing over 50. Source hashes, diff-check and clean worktree pass. Both directions are now
accepted with their limitations; no general positive delivery or full verifier is claimed.
