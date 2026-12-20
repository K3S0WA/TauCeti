# CoproductSaturation coordinator review — `smxvy3uyg/m1`

## Scope and verdict

Accepted exact source preservation only. The report and candidate remain in
`.ultramath/smxvy3uyg/m1/`; no canonical source or branch has been integrated.

The candidate `CoproductSaturation.lean` is byte-identical to the historical f62b7ea33356 source by
coordinator direct byte comparison. It has 227 lines, 11,152 bytes and SHA-256
`bbd7fafddaabc904cb3dce9fe1369151e59eb2f9dc5d6262a75cb0b29d5dfce4`. The report has SHA-256
`50cdc116cfdb9fe2969a00273a413eefdb35a5bb75447bc8787346a439ed43fd` and the API manifest
`b6318e77946575c3a705c9f4375d2ba61cfadf21f3376632dc0939541d9d47bb`.

## What was checked

The 15 source declarations match the report's inventory. The explicit pushout uses the selected
component and treats every other component as an isomorphism. Each two-stage summand chain changes
at the selected successor on `WithTop α`; eventual constancy covers the two stage possibilities;
colimits are evaluated componentwise and the endpoint natural isomorphisms identify the chain map
with `Sigma.map` in the correct direction. No hidden accessibility/coproduct saturation, Tau Ceti
dependency, family-wide isomorphism or finite-only replacement is introduced. The public theorem
remains a theorem pending the separate instance-safety review.

No matching Lean command was run. Direct import identity and the remaining inspected API evidence
cannot establish 4.38 elaboration, class synthesis or the axiom list. Those tasks, ownership/Q1–Q5
review and a clean scoped verifier receipt remain open.
