# MC §3.3.4 Direction A — coordinator acceptance

Accepted `62156e161210116d8686587ab72d854c1f68a4ce` on exact base
`9633cdbbf592b5d0ab21016b6618a5337a8fd7f9`, with one linear commit and two new files,
**319 additions**. SHA-256: `57f96c17ed14f96ad9eb520fc0dfb939d9c94d5f8204dce8d69fc6ddd74a84de`
and `2dce53a845e6e29769ec72862c12cb40e55885b96ffdae359ffc29cfdd1ebc7f`.

Generic `IsPullback x l r b` becomes `IsPushout b.op r.op l.op x.op`, so accepted §3.3.2 proves
exactly `WeakEquivalence x.op`, with both fibrant endpoints and the fibration preserved and no
right-properness addition. The actual-square theorems use the genuine §3.2.7 left-opposite-cone
characterization. Right properness gives `IsLeftProper Cᵒᵖ` for accepted §3.3.3 with a single
fibration. Both transpose forms and arbitrary localizations are correct. No §3.3.5 is used.

Independent replay passed exact hashes/scope, actual long lines, the **4,588-job --wfail** build,
both source replays, **14** ordinary-import allowlisted axiom reports, independent fibrant-pullback
and right-proper-transpose consumers, native LocalAxioms (**17 declarations/zero violations**),
focused two-module `isModule`, exact-base lint (**17 declarations/13 linters/no findings**) and
conservative spans at most **26**. No full verifier, external CI, push or PR is claimed. A is
selected for integration as the much smaller fully verified proof; B remains an accepted
independent alternative.
