# Open-work checks (read only, 2026-12-17)

GitHub REST searches against `TauCetiProject/TauCeti`, state `open`:

* `"accessible product"`: 0 results.
* `"presentable" "product"`: 1 result, #59133, `feat: construct Ω-spectra functorially by
  stabilization cells`; body concerns spectra/stabilization, not accessible products.
* `"1.1.3"`: 2 results, #61079 (loop Grassmannian, unrelated numbered source citation) and #56354
  (modular curves, unrelated numbered literature citation).
* Authenticated code search was attempted but returned 401 `Requires authentication`; it is not
  counted as evidence.

Remote `main` was `56ba3b759ecb58aa601ae69eb88ca290a115dca3`. Raw `Presentable/Pi.lean` and
`Presentable/Products.lean` return 404. Raw `Limits/Pi.lean` contains only evaluation faithfully,
epimorphism, and limit-preservation results. The comparison `1489af9...56ba3b7` returned 54 commits
and 224 changed files, none under `CategoryTheory/Presentable` or `CategoryTheory/Limits/Pi.lean`.
The presentable-path history query returned nine entries, none for product accessibility or pi
presentability. See `current-main-search.txt`.

`progress/QUEUE.md` assigns AL §1.1.3 to run `smxrrypw2`; no competing open Intention was found by
`intentions-search.log`.
