# MC §3.3.3 Direction A — coordinator acceptance

Accepted `7927041cebfd8dd573e5299ba77a56066272e996` on exact base
`5ec98cf6dfd162f327daff251d9797a4cb49684f`, with four linear commits and two new files,
**510 additions**. SHA-256: `cb457aaf92241d84a657fb16a40130f396cdd3f73abd4223f9afa9ab5ac63f0e`
and `c0e7e5b575404270f3290d0256443eb4dfcc02187f1632657551a5f6efcdffb2`.

The main theorem retains actual `IsPushout`, one designated cofibration, left properness and
arbitrary localizations, without input cofibrancy or weakness of the other leg. `_flip` covers the
other cofibration leg through actual transpose. The full-resolution result is a levelwise square
weak equivalence. Two terminal comparisons use left properness and actual pushout pasting, and the
final genuine localized-square isomorphism uses §3.2.3. No §3.3.2/later gluing or B theorem is used.

Independent replay passed exact hashes/scope, actual long lines, the **4,574-job --wfail** build,
both source replays, **7** ordinary-import allowlisted principal axiom reports, independent
full-resolution and both-leg consumers, native LocalAxioms (**50 declarations/zero violations**),
focused two-module `isModule`, exact-base lint (**50 declarations/13 linters/no findings**) and
conservative spans at most **50**. No full verifier, external CI, push or PR is claimed. A is
selected for integration as the smaller proof with the additional transpose API.
