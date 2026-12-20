# AL §7.1.3 — Lake warning-replay diagnosis and repair

Diagnosed and repaired 2026-12-20, at candidate head
`2133084d0fb1198ece4d711aef24b274d54258bb`.

## Finding

The complete verifier had passed precheck and both cache fetches but failed in its literal
`lake build --iofail` step. This was not a Lean error in either candidate module and was not a
second disk-exhaustion event. The workspace had 97 GiB free before every cache/build operation.

The 21 required failing Mathlib modules were exactly the 21 `.trace` files under the worktree's
Mathlib build directory that contained `No bibliography entry` warning entries. Their citations
are present in Mathlib's own `docs/references.bib`. However,
`Mathlib/Util/VersoRoles.lean:139-143` resolves that path relative to the **process working
directory**. In the Tau Ceti worktree `docs/references.bib` goes to
`docbuild/docs/references.bib`, whose bibliography does not contain those Mathlib entries.
Compiling these dependencies in the Tau Ceti workspace therefore stores warning logs even though
the mathematical compilation succeeds.

Lake 4.37.0's literal behavior is intentional:

* `Lake/CLI/Main.lean:319` maps `--iofail` to `failLv := .info`;
* `Lake/Build/Run.lean:118` fails a nonempty job log whose maximum level meets that threshold;
* `Lake/Build/Common.lean:241-258` replays the saved trace log on an up-to-date hit.

Thus `--no-cache` does not help: it disables downloads, not replay of local warning-bearing
traces. `--quiet` is also not a proof or verification repair; it changes output handling rather
than removing these trace conditions. A warning-fatal candidate build had already passed, and no
Tau Ceti source changes are indicated.

## Provenance comparison

The following command, with a fresh `df -h` gate and exit status 0, found the official archive for
the pinned Mathlib commit:

```sh
python3 .skill/tauceti-contribute/scripts/tauceti.py \
  --repo ../verify-accessible-completeness lake exe cache lookup \
  Mathlib.CategoryTheory.Limits.Filtered
```

It resolved to `.cache/mathlib/bcd9a16cad80e291.ltar`, whose comment identifies
`mathlib4@b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.

A single archive was unpacked only into `.scratch/al-7.1.3-cache-probe/filtered`. Its trace has
`depHash = 0e17cc22cddfa659`, the same output content hashes as the worktree trace, and **no**
`log` field. The previously failing generated trace was 5,056 bytes, marked `synthetic: false`,
and had one trace command and the two bibliography warnings. The cached archive's `Filtered`
`.olean`, `.olean.server`, `.olean.private`, `.ilean`, `.ir`, `.ir.sig` and `.c` are byte-identical
to the corresponding worktree files. The preserved main worktree also has the same dependency hash
and output content hashes with no logs. So the verified proof outputs were not corrupt; the local
rebuild had merely replaced cache-only trace metadata with a locally produced log.

The plain cache fetch skips this repair by design. `Cache/IO.lean:479-493`, the
`needsDecompression` check, compares the archive-header dependency hash with the trace dependency
hash, not the presence of warnings or the trace's local provenance. Since both hashes match,
plain `cache get` judges the module already decompressed. This explains why the ordinary complete
verifier's cache steps pass without changing the result.

## Non-destructive repair and actual checks

The documented Mathlib cache command `unpack!` forcibly decompresses linked, already downloaded
archives without deleting caches or manually editing traces. I ran it with the pinned wrapper:

```sh
python3 .skill/tauceti-contribute/scripts/tauceti.py \
  --repo ../verify-accessible-completeness lake exe cache unpack!
```

Result: **exit 0, 9,211 files decompressed in 16,358 ms**. Then:

```sh
python3 .skill/tauceti-contribute/scripts/tauceti.py \
  --repo ../verify-accessible-completeness lake build --iofail \
  Mathlib.CategoryTheory.Limits.Filtered
```

Result: **exit 0, `Build completed successfully (1734 jobs).`**

The resulting trace is the official 287-byte log-free trace. The candidate worktree stayed clean
at the unchanged head. Main source SHA-256 remained
`b3af55cc74c366cc39c2238966cff7a0d9bf0b7043a27c5d14929062c83631f6`, and checker SHA-256
remained `3dee0397c80c0ba289dbe2861acec2d56ed1825309ff0ac7a41e776673d62f82`.

Raw evidence:

* [official cache lookup](al-7.1.3-cache-lookup.log)
* [official unpack](al-7.1.3-cache-unpack-official.log)
* [successful targeted warning-failure build](al-7.1.3-target-build-iofail-success.log)
* [previous failed direct build](al-7.1.3-build-iofail-fail.log)
* [previous complete-verifier failure](al-7.1.3-verify-retry.log)

Those failures must not be presented as a passing complete receipt. The successful targeted
module build is also not a substitute for the subsequent unchanged-head complete scoped verifier.

## Independent engineering checks

Ultramath `smxvpaeur` used two Kimi/max members (400 steps/720 minutes). Its findings independently
confirmed the Lake `failLv` mechanism, using both the pinned source and a disposable-package replay
experiment. The second member tested first compile, replay, `--no-cache`, `--quiet` and info-only
`#check`; replayed warning failure under `--iofail` was reproduced outside Tau Ceti. The first
member independently confirmed the matching dependency hashes and cache-skip condition. No member
submitted a solution for a formal verdict; the coordinator inspected those findings, stopped the
run after its own successful targeted repair and before the complete verifier, and claims no
independently accepted mathematical result from that run. The accepted §7.1.3 proof audits remain
the previously completed two-candidate replays recorded in the coordinator review.
