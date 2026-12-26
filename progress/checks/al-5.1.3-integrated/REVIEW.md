# AL §5.1.3 — integrated coordinator acceptance

Base: integrated AL §3.2.2 head `5c005618f7316a2c7386a3b654613db259a6def4`.
Final integrated head: `5f49f24ebe36f92487f2e7ff5a37227e02d9dd65` on
`integrated/al-isofibration-suppliers`.

Accepted direction heads, preserved on their own branches:

- `al/algebra-forgetful-limits`: `d610d8f7b7c3308f2a5e5057416a442168410924`, replayed as
  `5faa65429fe47b57551e75e7bfd05a2de22a208e`;
- `al/coalgebra-forgetful-colimits`: `ef6db52dcf48361707586d8218ccc86b9bebe2b0`, replayed as
  `5f49f24ebe36f92487f2e7ff5a37227e02d9dd65`.

The algebra module constructs limit-induced endofunctor and pointed-endofunctor algebra structures;
naturality of the pointing and the original unit laws give the pointed law. The coalgebra module is
the colimit-induced dual, using counit naturality. Neither construction assumes preservation by the
endofunctor. The pointed and copointed forgetful functors are faithful and reflect isomorphisms.
The four standard endofunctor/monad/comonad creation APIs and all six isofibrations are consumed,
not reproved.

Direction gates:

- Algebra: **2,166-job build**, exact-source replay, native **50/0**, exact-base lint **50
  declarations/no findings**, spans at most **29**.
- Coalgebra: **2,166-job build**, exact-source replay, native **54/0**, exact-base lint **54
  declarations/no findings**.

Integrated exact-head gate (background job `jmy507ft5`, exit 0):

- Exactly two new canonical files, **+453/−0** against the base; both files equal the accepted
  sources byte-for-byte and the worktree is clean.
- One combined changed-module `--wfail` build: **2,168 jobs, pass**.
- Both exact-source warning-fatal replays: pass.
- Ordinary combined consumer: all **18** faithful/conservative/isofibration checks, all **six**
  creation instances, and **six** genuine binary product/coproduct witnesses in `Type 0`: pass.
- Fourteen principal axiom reports and two Q3 reports: all subsets of `propext`,
  `Classical.choice`, `Quot.sound`.
- The Q3 constant-`false` pointed morphism `PUnit → Bool` compiles and is proved not to be an
  isomorphism without the underlying-isomorphism premise.
- Native LocalAxioms: **104 declarations, zero violations**.
- Exact-base scoped lint: **104 declarations, 22 documentation checks, 13 environment linters, no
  findings**.
- Actual long-line gate passes; coordinator declaration spans are at most **29** (algebra 29,
  coalgebra 26).

Raw integrated logs are under `.scratch/integrated-al-5.1.3/logs/`; the driver is
`.scratch/integrated-al-5.1.3/review.sh`. Disk remained about **20 GiB free**, with the 15-GiB start
threshold checked before every build/replay and the 10-GiB floor satisfied.

AL §6.1.1 head `b6daf0449b8ad803c7b4bd229e9ca5e58a39ac4f` is **not** an ancestor of this
integrated head; their merge base is `acc4df3b149481dc82c441d5709f5221ef8b31c3`. AL §6.2.1
therefore needs a separately checked base containing both integrations.

No full verifier, full-library build, external CI, push, PR, issue or comment is claimed. This is a
local result on unmerged suppliers, not a stacked submission.
