# MC §2.3.2 Direction B — Q5 rejection

Reviewed `60cf36bd7aaaa07a6a697480f4b99702d80b3f91` on
`al/model-structure-uniqueness`, based on `e986486508deff72f3ed1ca546eb663a94c6f64e`.
Core SHA-256 `f068dc6375e3a925c29198023cc469a2fa1c8f566f55fabc206d1f15a54994a9`;
consumer SHA-256 `8986e199a2644633ae6b896e18a0d1a6821d4ffe86f16ac9fab42dfcdac54c18`.

The full mathematical target is present: raw `LeftHomotopyRel` precomposition, very good cylinder
transport on a shared `Precylinder`, source-model cofibrant-resolution reduction, weak-equivalence
equality, fibration recovery and `M₁ = M₂`. The consumer applies both conclusions and transports an
actual left derived pair, with canonical cochain-complex non-vacuity.

Independent coordinator replay passed actual `long_lines.py`, both warning-fatal replays, the
**4,344-job --wfail** build, all **six** principal axiom reports (only the allowed three), native
LocalAxioms (**24 declarations/zero violations**), and exact-base scoped lint (**22 declarations/
13 environment linters**). No mathematical rejection was found.

The submission was nevertheless rejected for the programme's Q5 limit of at most 50 lines per
proof/declaration:

- `isIso_map_of_leftHomotopyRel_precomp`, lines 80–156: **77 lines**;
- `weakEquivalence_of_modelStructure`, lines 306–358: **53 lines**.

The member was asked to split these into coherent helper lemmas while preserving the exact public
statements and proof route, then rerun the exact-base checks. This is a Q5 repair request, not a
mathematical counterexample. Direction B continues once with that verdict.
