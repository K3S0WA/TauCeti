# MC §3.2.2 Direction B — coordinator acceptance

Accepted `7e7bd5e20d80f7594d52142c1744fc03675a58f9`, whose parent is exactly
`49ab60578ab2e21d1b38417077876ea8d0ddf1a7`. The clean two-file TauCeti-only diff adds
`HomotopySquare.lean` (SHA-256
`adb22b09006aece024c8e97d8191409bd3b4f76babe070f529b47f571110ac2b`) and
`HomotopySquareConsumer.lean` (SHA-256
`d6ce6f3605e7d2d135a44864ed803a11fb5d6fe19f0a577ef451d0c3139ea6fe`).

The definition is source-faithful. `squareSpan S` is `span S.hom.left S.left.hom`, and
`squareCocone S` is `PushoutCocone.mk S.right.hom S.hom.right S.hom.w`; its vertex is
`S.right.right`. Thus `IsHomotopyCocartesian` is the accepted `IsHomotopyColimitCocone`
of the actual three-nonterminal-corner span, with no pushout or colimit existence premise.
The actual cospan cone is also exposed. `squareOp` and `squareUnop` use Mathlib's square
opposite construction; the opposite span has centre `op S.right.right` and cocone vertex
`op S.left.left`, with all four reversed edges checked. `IsHomotopyCartesian` is literally
the opposite cocartesian predicate. Public Hom-bijection introduction/elimination, `desc`,
`lift` and specification equations are present.

Identity squares are genuine non-vacuity witnesses for every localization at isomorphisms,
without assuming (co)limits. The proof establishes the localized Hom bijection directly by
centre evaluation and naturality, transports it to arbitrary localizations, and dualizes it.
The consumer constructs localized maps and proves their specification equations.

Independent coordinator replay passed exact commit/hash/scope and forbidden-construct checks,
actual `long_lines.py`, the **2,242-job --wfail** named build, both exact-source warning-fatal
replays, **20** ordinary-import signature/principal axiom reports (only `propext`,
`Classical.choice`, `Quot.sound`), native LocalAxioms (**60 declarations/zero violations**),
the focused two-module `isModule` audit, exact-base scoped lint (**58 declarations/13
environment linters/no findings**), and declaration spans at most **32/11** under the
coordinator convention that includes following documentation in the preceding span.

This is a complete local Direction B alternative, not full verification or external CI.
Direction A remains active; no integration is selected yet.
