# Coordinator review — bounded-image transport, Direction B

## Verdict

Accepted as an independently compiled transport proof on 2026-12-20. Accepting it stopped the
`smxw9il3b` swarm as solved with two accepted solutions. This is a local proof/semantic check,
not a duplicate package to concatenate with Direction A, not a new commit, not a fresh full scoped
verifier receipt, and not CI/review/publication evidence.

## Exact identity and source meaning

The final 859-line source has SHA-256
`9898cdfed49a289b24e59262b6cd836b3f3a7a17a0018948c0e19c91d1f4d716`.
The submitted member file, its named module copy, and the coordinator's copies are byte-identical;
`bounded-ball-transport-final.lean` is the coordinator source archive. Consumer SHA-256 is
`6ae0f0ce7547829b30fd85511e0d1473fb44407762667ad0d57314e43a4b2b3f`.

The source factorizes `φ = e ∘ univBallToOpenBall 0 hR` through `e`'s real bounded source. It proves
exact open-ball, sphere and closed-ball images and the resulting equality of the generic exterior
with the literal complement, not a merely isomorphic substitute. `Eq.rec` transports the generic
`sideChartedSpace` atlas to that literal complement; the boundary, interior, manifold theorem and
smooth subtype inclusion use four equality-elimination lemmas, not a newly asserted chart diagram.
The direct radial and polar calculations prove the same `1 ≤ r < R` annulus and the equality
`sphereBicollar φ a = e ∘ c_R ∘ sphereBicollar id a`. The n=1 wrapper has scoped `NeZero`; the
ordinary consumer verifies the two-point sphere boundary, interior and nonempty exterior.

No `sorry`, `admit`, new axiom, custom `set_option`, `native_decide`, anonymous example or weakened
ambient premise was found. The final transport file is an alternative to A: their helper namespaces
overlap and must not be concatenated as if they were one nonduplicating library package.

## Independent replay and artifacts

All Lean elaboration used the pinned wrapper with the matching m1 worktree and no second cache.
From `.scratch/coordinator-bounded-transport-review/` as the source root:

1. Exact submitted source replay with `lake env lean -DwarningAsError=true` — **PASS**;
   `bounded-ball-transport-final-coordinator-replay.log`.
2. Named module build from a separate hash-pinned copy, using `-R` — **PASS**;
   `bounded-ball-transport-final-coordinator-module.log`.
3. Ordinary-import n=1 consumer — **PASS**;
   `bounded-ball-transport-final-coordinator-consumer.log`.
4. Official native `LocalAxioms` — **107 declarations, zero violations**;
   `bounded-ball-transport-final-coordinator-fast-axioms.log`.

The first coordinator checker call supplied the module's `Boundary` directory as the artifacts
root; it failed on the resulting doubled path. That failed call is retained. Repeating the same
checker with `.lake/build/lib/lean` as the library root gave the verdict above. This was an
invocation correction, not a proof repair.

The rebuilt artifact hashes are byte-identical to m2's final artifacts:

| Part | Size (bytes) | SHA-256 |
|---|---:|---|
| `.olean` | 264784 | `a7f45c505c04de730334b52b283b9145e1c0529c1dd9aa09b42656d758a033c8` |
| `.olean.private` | 1123320 | `80ab5be39b4ae29a89542912e712bbaafc438eb226276217f8270f141b614f20` |
| `.olean.server` | 26736 | `696a3175d615c2a508c3e734e7fdd7f82b14e800252a0e56aeb5d5ff496a400d` |
| `.ir` | 85192 | `2759ccd3221186c52a4bd4bc1ffb42e0d39a7345193b29c28efa273cb25874b1` |
| `.ir.sig` | 248 | `383b5f3fea9644b880e0364ce0be16dc894d0072152230f53095d52e2de1a1d9` |

Copies are in `bounded-ball-transport-artifacts/`; full source/artifact hashes and disk reading are
in `bounded-ball-transport-final-coordinator-hashes.log`. m1's tracked source remains clean, and
89 GiB was free after its dependency artifacts and the transport replay. No second large cache was
installed. The source and logs distinguish the initial rejected source-only report, intermediate
header/parser errors, the invalid generic scoped-lint scope and this final exact replay.

Direction A remains separately accepted at `ac9ec349327a44d6553a5fe059b59b4a19ed129b` with the
complete six-stage clean receipt. Direction B adds independent proof evidence but does not inherit
or forge a second full receipt.
