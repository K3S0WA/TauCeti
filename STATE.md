# Stage 2 integrated Smith and coproduct candidate — 2026-12-17T14:29:05+00:00

## Builds and current check

`programme`'s merged Recognition was rebuilt to replace the stale artifact (m1 identified the old API
at 08:49 vs current source 14:06). Both CoproductSaturation and Smith then built with the repository
linter. One unused Type-example binder `hj` was renamed `_` before successful build. Ordinary
Downstream.lean passed with warnings as errors, full exact signatures and only allowed axioms.
No mathematical statement was changed by that fix.

The accepted files are in `stage2/prerequisites/` and `stage2/MC-4.2.2/`. Member REVIEW.md and
Downstream/axioms evidence are included. Run `smxrnn0eo` is interpreting both modules independently
without roadmap text. Target commits wait for that check and fresh final verification.

## Accepted Smith content

- `@[instance_reducible] smithModelCategory`, backed by a private existence theorem;
- weak equivalences W, cofibrations I.rlp.llp, fibrations (I.rlp.llp ⊓ W).rlp,
  trivial cofibrations I.rlp.llp ⊓ W, trivial fibrations I.rlp;
- small dense J from Beke Lemma 1.9; generated lifting-class equality and corrected recognition API;
- exact `exists_modelCategory_of_smith` with small J and no coproduct/accessibility premise;
- compiling discrete-density witness and Type W=top injective–surjective example.

Other set-specific class computations and the alternative Check stay unformalized and must be disclosed
as such. The older failed Smith blockers are superseded by supplied coproduct saturation code.

## Next actions

1. Accept statement interpretations only if they match items 2, 5 and 6 above; then commit
   CoproductSaturation and Smith separately.
2. Run a fresh isolated scoped verifier on current source, not the stale overlay or old receipts.
3. Then continue Roadmap A in order: AL Layers 1,2,3,6 and AL §7.1.4 as readiness permits, then
   WFS §2.1.3/§2.1.4/§3.1/§3.2 and MC §4.1.1–§4.1.3/rest §4.2.1; MC Layers 1–3 can fill a batch.
   Repeat recognition merge checks at milestones.
