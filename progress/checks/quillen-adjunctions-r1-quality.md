# Full Quality pass — pr/quillen-adjunctions-r1, revision 7969d70ba4da

This block belongs with [the scoped receipt](quillen-adjunctions-r1-receipt.json), on exact source
hash `d14b24213c5e552a77173affe4d4e22d911e495effa2ca08cae26a72566356b5`.
The receipt is local and complete, not a public CI or merge result. Q1/Q2 duplicate audits were
performed against pinned Mathlib, freshly fetched Tau Ceti main `cb243b0c74016b…`, and live open
PRs. All 43 explicit source declaration commands are included; 65 compiled declarations were also
axiom checked by the scoped verifier. Two independent source-only Q3 reports were accepted after
coordinator mathematical review; they introduce no new Lean declarations or compilation claim.

Quality pass:
- Q1 Mathlib duplicates: checked — no existing or more general Quillen API was found in pinned Mathlib. The one generic WFS inverse-image equivalence uses, but is not a wrapper for, the native `Adjunction.hasLiftingProperty_iff`; identity/composite/opposite and slice closure results consume the actual class structures rather than renaming a Mathlib theorem.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — exact declaration names and defining content were checked at upstream `cb243b0c74016b…` and through live PR queries. Only review target #63040 supplies this API; this branch is its requested review revision, with all four new Over/Under instances. Other `mapPullbackAdj` PRs belong to distinct constructions and were compared by changed paths/content, not by name only.
- Q3 Hypotheses: checked — full `[ModelCategory C]`/`D`/`E` is needed to state the current class signatures (while the primitive preservation properties could be weakened to category-with-classes data); each retained substantive WFS, Quillen, cofibration/fibration, weak-equivalence, adjunction/composition/opposite, and post/adjunction premise has a full-model counterexample in [q3-wfs.md](quillen-adjunctions-r1-review/q3-wfs.md) and [q3-mapping-and-formation.md](quillen-adjunctions-r1-review/q3-mapping-and-formation.md). The walking-arrow models establish finite limits/colimits and all WFS obligations; opposite orientations, Over-1/Under-0 slices, and pullback/pushout formation inputs are explicit. Formation-only category/functor/morphism/slice arguments are labelled needed to state, not used as disguised truth hypotheses. No extra premises were added to `Over.map`/`Under.map`, whose underlying-arrow projections are unchanged.
- Q4 Section variables: checked — each declaration uses its category/model, WFS, Quillen, adjunction, and morphism instances; the generic WFS lemma has no `ModelCategory` premise. `E` occurs only at the composite declarations, and no surplus hidden category, fibrancy, or lifting premise was retained. This manual binder/section audit is also backed by the full repository warning and lint stages.
- Q5 Proofs of at most 50 lines: checked — all proof blocks/declarations were inspected after integration. The longest declaration span, including its statement before trimming, is 27 lines; no declaration/proof exceeds 50 lines. Both Hovey cases specialize a single generic lemma, and adjunction/functor closure results use common class/preservation declarations rather than duplicate proofs.

No PR/issue/comment or public claim is created by this internal quality record. Before any fork
submission is called verified/published, its exact public branch head still needs confirmation.
