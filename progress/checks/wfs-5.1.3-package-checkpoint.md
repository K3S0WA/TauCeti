# WFS §5.1.3 submission packaging checkpoint — 2026-12-19T10:07Z

## Publication and exact receipts

Both independent branches descend directly from upstream main `9c8134debbbd…` and neither is an
ancestor of the other. Shared prerequisites are copied explicitly into each branch; no previously
listed `pr/` branch is changed or depended on.

- **Coalgebra**: `pr/algebraic-coalgebra-double` at `7361a565660c1af0b7843e0ebd1cf6154bc1f148`,
  14 files, 2,945 additions. Verified `ALL LOCAL CHECKS PASS` on a fixed-head clean worktree:
  build 39s, test 40s, lint 194s, 602 declarations, zero axiom violations, 75,371 module-system
  declarations. Exact extra forgetful consumer passes. Fork publication is confirmed publicly at
  that exact head. Recorded in `progress/SUBMISSIONS.md`.
- **Algebra**: `pr/algebraic-algebra-double` locally at `e59d31ca6e2d6210c79f7c9636df84de68dc8d05`,
  13 files, 2,999 additions. Verified `ALL LOCAL CHECKS PASS` at that exact head: build 65s,
  test 50s, lint 201s, 648 declarations, zero axiom violations, 75,370 module-system declarations.
  FIVE publication attempts, including the connector's explicit new-branch lease and a later normal retry, returned `github_unavailable: the platform's git did not finish in time`.
  The connector and fork public API both reported the branch absent after the first attempt.
  Therefore the branch is **not yet listed in SUBMISSIONS.md**, not claimed published, and its receipt
  is filed as `checks/algebra-double-{receipt-prepublish.json,verify-prepublish.log}` pending a checked remote result. All five attempts were followed by a public API check and the
  branch remained absent. A further attempt must use this exact head and must recheck first;
  it may use the connector's explicit new-branch lease only while that absence remains confirmed.

No PR or issue/comment was opened. A local receipt is not external CI, upstream review or merge
evidence. Current upstream pin is `9c8134debbbd9deaa4c9e0b0bf056a122a438d8a`.

## Dependency and lint corrections (mathematical interfaces retained)

The accepted full-proof archive remains in `progress/accepted/wfs-5.1.3`. Packaging removes only
unused retract-class realization machinery. Coalgebra retains the needed projected/free algebra
constructors while importing exact copointed and structured-lift APIs; full counit/coassoc remains.
Algebra uses a 129-line right-cloven module with the original equations instead of the whole
left-and-right-cloven/structure-lift package. The full algebra `AlgebraOn` unit and monad
associativity, and the full indexed `VerticalAlgebra`, remain in force. Both siblings build their
own generic `UnderlyingSquares` helper, and there is no coalgebra-to-algebra import or reverse
import dependency.

The final coalgebra head removes four inappropriate `simp` attributes and repeats full verification.
The final algebra one renames `AlgebraHomOn.of_lift` to `ofLift` at its sole definition/use,
removes inappropriate/unnecessary simp attributes including two redundant projection rules, and
restores the general `ofAlgebra_compAlgebra` simp rule while dropping the indexed normalization
that the scoped linter rejected. All of these changes preserve theorem statements (up to the required
name correction). Actual PR-scoped build/test/axiom/lint receipts are used; no older failed receipt
is rewritten as a pass. Earlier failures, including a checkout-changed verification run, are setup
or lint issues now fixed. Complete module builds were replayed after every correction before the
final verification requests.

## Queue direction and remote block

The WFS §5.1.3 mathematical goal was already accepted independently. At this checkpoint the only
unfinished packaging operation is the remote algebra push. The next Roadmap A proof target is
WFS §5.1.4 recognition, using the complete accepted double-category interfaces. It must have a
fresh source-and-ownership check before any proof work; it is not automatically assumed ready from
the existence of an `Intention` issue alone.
