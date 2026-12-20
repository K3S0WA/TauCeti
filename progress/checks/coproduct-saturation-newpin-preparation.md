# CoproductSaturation: matching-pin candidate preparation

`pr/coproduct-saturation` is a clean independent local branch at
`9b18476b158c3b6ffc5a809468c5d4767905fb66`, directly on upstream main
`2dff457a7e804ea7005581a0250ae2bf38c2f644`.

It adds only `TauCeti/CategoryTheory/MorphismProperty/CoproductSaturation.lean`: 227 lines,
SHA-256 `2620aca2becf214a95ed72d75b3912275855df334128eac46f8534e67313131a`.
The bytes match the accepted `smxvy3uyg/m2` candidate exactly. Both source-preservation and
packaging/instance/ownership review directions were accepted separately.

The direct old/new Mathlib source comparison passed for all three imports. Their pinned names and
hashes are in `coproduct-saturation-direct-imports-4.38.txt`; that fact alone is not compilation.
The full Quality pass is recorded in `coproduct-saturation-quality.md`, the complete instance edit
in `instance-policy.diff`, and per-declaration checks in `DECLARATION_OBLIGATIONS.tsv`.
No branch outside `TauCeti/`changed, no additional helper is included, and there is no Smith or
#59133 dependency.

The committed candidate is not yet compiled or listed in SUBMISSIONS. Generic and explicit instance
consumers, allowed axioms, warning-fatal elaboration and a complete clean receipt remain to be run.
