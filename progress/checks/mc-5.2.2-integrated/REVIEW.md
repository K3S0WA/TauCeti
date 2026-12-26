# MC §5.2.2 — integration review

Integrated head: `21b0c3123559a50d198254100e0ac973e465d27f`, with parent
`f013d534ff41733cea0fd847efda125d189d1926`. The accepted file is unchanged, including SHA-256
`74fa3f872980efa9ac32ca89f8bf56e5dd9d13687cb6e3b0085924d922232138`.

A clean detached checkout with the pinned package cache passed:

- Exact parent, one-file scope, source hashes and forbidden-construct scan.
- Actual long-line and declaration-span checks (maximum 50).
- Named `--wfail` build: **1,920 jobs, pass**.
- Warning-fatal source and ordinary-import consumer with three standard-only axiom reports.
- Native LocalAxioms: **8 declarations, zero violations**.
- Exact-base scoped lint: **8 declarations, 13 environment linters, no findings**.

No full verifier, external CI, push, PR, issue or comment is claimed.
