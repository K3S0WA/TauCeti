# Upstream merge review — `e79d36bc3fac6463660f9bfeaeb59f9571541be2`

Merged `6b499472c3d0a85cfd01265ba898e62e04b82f77` into `99cc7b6fdc47fcd0b3eb459c0f6dd712f5b79310`.
The three conflicts preserve both sides: upstream lifting/adjunction documentation and inverse-image
WFS theorem; local over/under/product WFS and uniqueness content; all four local-diffeomorphism and
smooth-embedding manifold theorems. The two superseded local small-object modules were removed and
their importers now use upstream `SmallObject/LocallyPresentable.lean`.

The first combined build failed in `Smith.lean` after Mathlib's protected
`MorphismProperty.Arrow.mk` came into scope; the ordinary arrow API is now qualified throughout.
The replay then exposed opaque `IsLocalDiffeomorphAt`; the retained proof now uses the public
`localInverse` API rather than unpacking the definition. Both failure logs remain in
`.scratch/merge-6b499472/logs/`. All five affected source files pass warning-fatal replay and the
combined build in `changed-modules-final.log` passes. A `--wfail` build of the entire merge is not
claimed because replaying upstream Mathlib dependencies emits their existing bibliography warnings.

Only three rebuildable checker binaries from earlier accepted checks were removed to satisfy the
15 GiB build-start rule; driver sources, the current axiom checker, all sources, commits, refs and
receipts were retained. See `cleanup.log`.

Follow-up commit `8bcfd8b4abc7759771bcd9f50daf7fa8d48f996a` contains the local-inverse repair,
which was still unstaged in the original merge commit. The exact file at that follow-up head is the
one that passed `model-change-focused-replay.log`.
