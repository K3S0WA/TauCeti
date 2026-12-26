# MC §6.1.3 — direct recognition acceptance

Accepted `450b2ef3ba4a412f154f9845e40f5021777b6b4c` on
`al/projective-diagram-model`, over `fcb8232c8d923e2edb951ad870351b7719dfa507`.

The explicit `ofHoms` representable generators are identified with strict images using
`strictMap_ofHoms` and `iSup_ofHoms`, and are small in universe `w`. RLP is levelwise. Direct
acyclicity uses evaluation's right adjoint and product closure through `MorphismProperty.limMap`.
All five class equations and cofibrant/combinatorial generation are proved; the combinatorial form
derives its size, colimit and small-object premises without universe inflation or artificial Arrow
smallness. The named structures avoid a global competing instance.

Independent checks: exact one-file `+416` scope and identical submitted source; actual long lines;
spans at most 45; **2,780-job** `--wfail` build; source and two-object consumer replays; nine
standard-only axiom reports; native LocalAxioms **34/0**; exact-base scoped lint
(**33 declarations/13 linters/no findings**).

The swarm is closed solved. No full verifier, external CI, push, PR or stacked publication is
claimed.
