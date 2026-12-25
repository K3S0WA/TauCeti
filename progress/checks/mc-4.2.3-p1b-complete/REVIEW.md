# Accepted P1b — selected-cell reindexing, cutoffs and filtered unions

Accepted clean head `d1690233ee61f7c1eb2d78e4fd9fd98c3a36f31a` on
`al/cell-subcomplex`, two commits on allocated base
`cb37cf174c5ebe2e94647155fe291ba29f5b4150`: 942 additions in four TauCeti files.

`Attachment.reindex` centrally transports both pushout squares and eliminates endpoint equalities
once, avoiding the rejected cast/HEq approach. Cutoffs preserve original attaching squares and use
terminal-prefix colimits. Filtered unions compute stagewise; `underSquare_isPushout` and the final
under-category argument establish selected-cell pushouts, `union_original` preserves the witnessing
member's original square, and unselected transitions are colimits of isomorphisms.
`arrow_cutoff_mem` and `arrow_union_mem` use accepted flattening for actual cell membership, not
nested membership. Ordinary-import consumers cover empty/total/selected cases and concrete squares.

Independent coordinator replay confirmed exact two-commit/four-file scope and passed actual
`long_lines.py`, the 2,660-job four-module `--wfail` build, all four warning-fatal replays, native
LocalAxioms **249/0**, 15 ordinary-import standard-only axiom reports, focused isModule **4/4**,
declaration spans, and exact-base scoped lint **249 declarations/13 linters/no findings**.

This does not assert filtered small-subcomplex exhaustion, Corollary 8.7.7 or the full PGM theorem.
No full verifier, external CI, push or PR is claimed.
