# WFS §4.2.1 statement and quality audit

Base: `069475bc8dbc2e8d2a01e14e9a74ad98a3d10fcc`.
Scope: `Cloven.lean` and `LiftedFactorization.lean` only; +1131 lines, new file 1048 lines.

## Statement audit

* `ClovL.ofIsIso` and `ClovR.ofIsIso` expose canonical structures with section/retraction,
  compatibility, `homMk`, and object/map/forget computation rules.
* `clovLLeftLiftedCounitSourceIso` is the actual source component of the supplied projection
  counit. Its inverse comes from the GKR auxiliary square and `Adjunction.homEquiv`.
  `clovLLeftLiftedCounitSourceNatIso` proves naturality using the actual counit naturality.
* `clovLLeftLiftedI`, `clovLLeftLiftedP`, and `clovL_leftLifted_fac_app` give the named
  functorial factors and identity. `clovLLeftLiftedFactorization` packages them with the
  lifted-left membership proof and `Z` object/map and `i`/`p` computation APIs.
* `clovLLeftLiftedArrowIso`, `clovLLeftLiftedTransport`,
  `clovLLeftLiftedTransportIso`, and `clovLLeftLiftedTransport_obj_eq` are the actual
  isofibration transport and strict projection equality. `clovLLeftLiftedTransport_counit`
  equates the transported actual counit with the normalized square `(𝟙_X, ρ_f)`.
* The dual API uses the actual projection unit: `clovRRightLiftedUnitTargetIso`,
  `clovRRightLiftedUnitTargetNatIso`, `clovRRightLiftedI`, `clovRRightLiftedP`,
  strict transport, and `clovRRightLiftedTransport_unit`, normalized as `(i_f, 𝟙_Y)`.
* The normalized core is generalized to an arbitrary `FunctorialFactorizationData`; full
  accessible-WFS appears only in the image/class-membership results and their packaged
  factorizations. The two `FactorizationChosen` declarations use exactly the accepted
  accessible-WFS, local-presentability and projection-adjunction hypotheses. No second-factor
  class strengthening beyond Proposition 2.15 is claimed: the unused side of each packaged class
  is `⊤`.
* Ordinary-import `TypeZeroConsumer.lean` checks both general APIs and `𝟙 Bool`: factorization,
  first-factor isomorphism, strict transported counit/unit, and normalized components.
  `SimpAudit.lean` exercises all 38 new simp lemmas; `Axioms.lean` covers 74 public declarations.

## Declaration-by-declaration Q1–Q5

All Q2 lines record searches of TauCeti/Mathlib by name and statement (`ClovL`, `ClovR`,
`ofIsIso`, `homMk`, counit/unit source/target isomorphisms, isofibration transport,
`Adjunction.homEquiv`, `NatIso.ofComponents`, whiskering, and functorial factorization), and
GKR Proposition 2.15 was read at arXiv:1802.09889v1. The supplied #7256 check reports no
competing claim/PR. Q4 also checks independent universe parameters and the ordinary-import
`Type 0` left/right consumers. Q5 uses the character-counted span script; no line exceeds 100.



### 1. `FunctorialFactorizationData.ClovL.ofIsIso`

- Q1: checked — named canonical iso-cloven data and intro/elimination/computation API, with the dual included.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — `IsIso` is retained because the section/retraction uses `inv`; the category, factorization, and arrow are data, with no accessible-WFS or adjunction instance.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 5 lines (limit 50); all source lines at most 100 characters.

### 2. `FunctorialFactorizationData.ClovL.ofIsIso_obj`

- Q1: checked — named canonical iso-cloven data and intro/elimination/computation API, with the dual included.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — `IsIso` is retained because the section/retraction uses `inv`; the category, factorization, and arrow are data, with no accessible-WFS or adjunction instance.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 4 lines (limit 50); all source lines at most 100 characters.

### 3. `FunctorialFactorizationData.ClovL.ofIsIso_sectionMap`

- Q1: checked — named canonical iso-cloven data and intro/elimination/computation API, with the dual included.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — `IsIso` is retained because the section/retraction uses `inv`; the category, factorization, and arrow are data, with no accessible-WFS or adjunction instance.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 5 lines (limit 50); all source lines at most 100 characters.

### 4. `FunctorialFactorizationData.ClovL.ofIsIso_compatibility`

- Q1: checked — named canonical iso-cloven data and intro/elimination/computation API, with the dual included.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — `IsIso` is retained because the canonical formula uses `inv`; `F`, the other cloven object, and the square are used, and no non-isomorphic generalization is claimed.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 8 lines (limit 50); all source lines at most 100 characters.

### 5. `FunctorialFactorizationData.ClovL.homMkOfIsIso`

- Q1: checked — named canonical iso-cloven data and intro/elimination/computation API, with the dual included.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — `IsIso` is retained because the canonical formula uses `inv`; `F`, the other cloven object, and the square are used, and no non-isomorphic generalization is claimed.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 8 lines (limit 50); all source lines at most 100 characters.

### 6. `FunctorialFactorizationData.ClovL.homMkOfIsIso_f`

- Q1: checked — named canonical iso-cloven data and intro/elimination/computation API, with the dual included.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — `IsIso` is retained because the canonical formula uses `inv`; `F`, the other cloven object, and the square are used, and no non-isomorphic generalization is claimed.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 5 lines (limit 50); all source lines at most 100 characters.

### 7. `FunctorialFactorizationData.ClovL.homMkOfIsIso_forget`

- Q1: checked — named canonical iso-cloven data and intro/elimination/computation API, with the dual included.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — `IsIso` is retained because the canonical formula uses `inv`; `F`, the other cloven object, and the square are used, and no non-isomorphic generalization is claimed.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 11 lines (limit 50); all source lines at most 100 characters.

### 8. `FunctorialFactorizationData.ClovR.ofIsIso`

- Q1: checked — named canonical iso-cloven data and intro/elimination/computation API, with the dual included.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — `IsIso` is retained because the section/retraction uses `inv`; the category, factorization, and arrow are data, with no accessible-WFS or adjunction instance.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 5 lines (limit 50); all source lines at most 100 characters.

### 9. `FunctorialFactorizationData.ClovR.ofIsIso_obj`

- Q1: checked — named canonical iso-cloven data and intro/elimination/computation API, with the dual included.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — `IsIso` is retained because the section/retraction uses `inv`; the category, factorization, and arrow are data, with no accessible-WFS or adjunction instance.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 4 lines (limit 50); all source lines at most 100 characters.

### 10. `FunctorialFactorizationData.ClovR.ofIsIso_retractionMap`

- Q1: checked — named canonical iso-cloven data and intro/elimination/computation API, with the dual included.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — `IsIso` is retained because the section/retraction uses `inv`; the category, factorization, and arrow are data, with no accessible-WFS or adjunction instance.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 5 lines (limit 50); all source lines at most 100 characters.

### 11. `FunctorialFactorizationData.ClovR.ofIsIso_compatibility`

- Q1: checked — named canonical iso-cloven data and intro/elimination/computation API, with the dual included.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — `IsIso` is retained because the canonical formula uses `inv`; `F`, the other cloven object, and the square are used, and no non-isomorphic generalization is claimed.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 8 lines (limit 50); all source lines at most 100 characters.

### 12. `FunctorialFactorizationData.ClovR.homMkIntoIsIso`

- Q1: checked — named canonical iso-cloven data and intro/elimination/computation API, with the dual included.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — `IsIso` is retained because the canonical formula uses `inv`; `F`, the other cloven object, and the square are used, and no non-isomorphic generalization is claimed.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 8 lines (limit 50); all source lines at most 100 characters.

### 13. `FunctorialFactorizationData.ClovR.homMkIntoIsIso_f`

- Q1: checked — named canonical iso-cloven data and intro/elimination/computation API, with the dual included.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — `IsIso` is retained because the canonical formula uses `inv`; `F`, the other cloven object, and the square are used, and no non-isomorphic generalization is claimed.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 5 lines (limit 50); all source lines at most 100 characters.

### 14. `FunctorialFactorizationData.ClovR.homMkIntoIsIso_forget`

- Q1: checked — named canonical iso-cloven data and intro/elimination/computation API, with the dual included.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — `IsIso` is retained because the canonical formula uses `inv`; `F`, the other cloven object, and the square are used, and no non-isomorphic generalization is claimed.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 7 lines (limit 50); all source lines at most 100 characters.

### 15. `clovLLeftLiftedIdentity`

- Q1: checked — private shared identity-square scaffolding only; no target content is hidden in hypotheses.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — no non-isomorphic identity-image generalization is claimed because `ofIsIso` uses an inverse. `F` is arbitrary and no accessible-WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 11 lines (limit 50); all source lines at most 100 characters.

### 16. `clovLLeftLiftedIdentityHom`

- Q1: checked — private shared identity-square scaffolding only; no target content is hidden in hypotheses.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — `F`, `A`, and `sq` are arbitrary data, not removable classes; the local `IsIso` is proved from `Functor.map_id`. No non-iso compatibility generalization is claimed.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 26 lines (limit 50); all source lines at most 100 characters.

### 17. `clovLLeftLiftedCounitSourceIso`

- Q1: checked — the actual adjunction (co)unit component and its naturality are used.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 50 lines (limit 50); all source lines at most 100 characters.

### 18. `clovRRightLiftedIdentity`

- Q1: checked — private shared identity-square scaffolding only; no target content is hidden in hypotheses.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — no non-isomorphic identity-image generalization is claimed because `ofIsIso` uses an inverse. `F` is arbitrary and no accessible-WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 11 lines (limit 50); all source lines at most 100 characters.

### 19. `clovRRightLiftedIdentityHom`

- Q1: checked — private shared identity-square scaffolding only; no target content is hidden in hypotheses.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — `F`, `A`, and `sq` are arbitrary data, not removable classes; the local `IsIso` is proved from `Functor.map_id`. No non-iso compatibility generalization is claimed.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 26 lines (limit 50); all source lines at most 100 characters.

### 20. `clovRRightLiftedUnitTargetIso`

- Q1: checked — the actual adjunction (co)unit component and its naturality are used.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 42 lines (limit 50); all source lines at most 100 characters.

### 21. `clovRRightLiftedUnitTargetIso_hom`

- Q1: checked — the actual adjunction (co)unit component and its naturality are used.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 22. `clovRRightLiftedUnitTargetNatIso`

- Q1: checked — the actual adjunction (co)unit component and its naturality are used.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 15 lines (limit 50); all source lines at most 100 characters.

### 23. `clovRRightLiftedUnitTargetNatIso_hom_app`

- Q1: checked — the actual adjunction (co)unit component and its naturality are used.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 24. `clovRRightLiftedUnitTargetNatIso_inv_app`

- Q1: checked — the actual adjunction (co)unit component and its naturality are used.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 25. `clovRRightLiftedI`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 11 lines (limit 50); all source lines at most 100 characters.

### 26. `clovRRightLiftedP`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 13 lines (limit 50); all source lines at most 100 characters.

### 27. `clovRRightLiftedI_app`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 9 lines (limit 50); all source lines at most 100 characters.

### 28. `clovRRightLiftedP_app`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 14 lines (limit 50); all source lines at most 100 characters.

### 29. `clovR_rightLifted_fac_app`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 28 lines (limit 50); all source lines at most 100 characters.

### 30. `clovLLeftLiftedCounitSourceIso_hom`

- Q1: checked — the actual adjunction (co)unit component and its naturality are used.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 31. `clovLLeftLiftedCounitSourceNatIso`

- Q1: checked — the actual adjunction (co)unit component and its naturality are used.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 15 lines (limit 50); all source lines at most 100 characters.

### 32. `clovLLeftLiftedCounitSourceNatIso_hom_app`

- Q1: checked — the actual adjunction (co)unit component and its naturality are used.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 33. `clovLLeftLiftedCounitSourceNatIso_inv_app`

- Q1: checked — the actual adjunction (co)unit component and its naturality are used.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 34. `clovLLeftLiftedI`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 14 lines (limit 50); all source lines at most 100 characters.

### 35. `clovLLeftLiftedP`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 11 lines (limit 50); all source lines at most 100 characters.

### 36. `clovLLeftLiftedI_app`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 15 lines (limit 50); all source lines at most 100 characters.

### 37. `clovLLeftLiftedP_app`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 9 lines (limit 50); all source lines at most 100 characters.

### 38. `clovL_leftLifted_fac_app`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 28 lines (limit 50); all source lines at most 100 characters.

### 39. `clovLLeftLiftedArrowIso`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 24 lines (limit 50); all source lines at most 100 characters.

### 40. `clovLLeftLiftedArrowIso_hom_left`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 41. `clovLLeftLiftedArrowIso_hom_right`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 9 lines (limit 50); all source lines at most 100 characters.

### 42. `clovLLeftLiftedArrowIso_inv_left`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 43. `clovLLeftLiftedArrowIso_inv_right`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 9 lines (limit 50); all source lines at most 100 characters.

### 44. `clovLLeftLiftedTransport`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 13 lines (limit 50); all source lines at most 100 characters.

### 45. `clovLLeftLiftedTransportIso`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 12 lines (limit 50); all source lines at most 100 characters.

### 46. `clovLLeftLiftedTransport_isHomLift`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 15 lines (limit 50); all source lines at most 100 characters.

### 47. `clovLLeftLiftedTransport_obj_eq`

- Q1: checked — literal strict projection equality for the named isofibration lift.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 16 lines (limit 50); all source lines at most 100 characters.

### 48. `clovLLeftLiftedCounitHom`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 49. `clovLLeftLiftedCounitHom_left`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 50. `clovLLeftLiftedCounitHom_right`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 51. `clovLLeftLiftedTransport_counit`

- Q1: checked — equates the actual transported (co)unit with the normalized square, not an arbitrary square.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 43 lines (limit 50); all source lines at most 100 characters.

### 52. `clovLLeftLiftedI_mem`

- Q1: checked — class membership follows from the named strict transport and accepted image theorem.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — full `h` is retained only for `image_clovL_leftLifted_π₁`/`image_clovR_rightLifted_π₁`; bare `F` does not provide class identification. `adj` is used for transport and `⊤` has no proof premise.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 21 lines (limit 50); all source lines at most 100 characters.

### 53. `clovLLeftLiftedFactorization`

- Q1: checked — named functorial factorization and computation/class APIs; no existence-only or stronger-class replacement.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — full `h` is retained only for `image_clovL_leftLifted_π₁`/`image_clovR_rightLifted_π₁`; bare `F` does not provide class identification. `adj` is used for transport and `⊤` has no proof premise.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 15 lines (limit 50); all source lines at most 100 characters.

### 54. `clovLLeftLiftedFactorization_Z_obj`

- Q1: checked — named functorial factorization and computation/class APIs; no existence-only or stronger-class replacement.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — full `h` is retained only for `image_clovL_leftLifted_π₁`/`image_clovR_rightLifted_π₁`; bare `F` does not provide class identification. `adj` is used for transport and `⊤` has no proof premise.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 13 lines (limit 50); all source lines at most 100 characters.

### 55. `clovLLeftLiftedFactorization_Z_map`

- Q1: checked — named functorial factorization and computation/class APIs; no existence-only or stronger-class replacement.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — full `h` is retained only for `image_clovL_leftLifted_π₁`/`image_clovR_rightLifted_π₁`; bare `F` does not provide class identification. `adj` is used for transport and `⊤` has no proof premise.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 13 lines (limit 50); all source lines at most 100 characters.

### 56. `clovLLeftLiftedFactorization_i_app`

- Q1: checked — named functorial factorization and computation/class APIs; no existence-only or stronger-class replacement.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — full `h` is retained only for `image_clovL_leftLifted_π₁`/`image_clovR_rightLifted_π₁`; bare `F` does not provide class identification. `adj` is used for transport and `⊤` has no proof premise.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 57. `clovLLeftLiftedFactorization_p_app`

- Q1: checked — named functorial factorization and computation/class APIs; no existence-only or stronger-class replacement.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — full `h` is retained only for `image_clovL_leftLifted_π₁`/`image_clovR_rightLifted_π₁`; bare `F` does not provide class identification. `adj` is used for transport and `⊤` has no proof premise.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 22 lines (limit 50); all source lines at most 100 characters.

### 58. `clovRRightLiftedArrowIso`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 25 lines (limit 50); all source lines at most 100 characters.

### 59. `clovRRightLiftedArrowIso_hom_left`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 9 lines (limit 50); all source lines at most 100 characters.

### 60. `clovRRightLiftedArrowIso_hom_right`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 61. `clovRRightLiftedArrowIso_inv_left`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 9 lines (limit 50); all source lines at most 100 characters.

### 62. `clovRRightLiftedArrowIso_inv_right`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 63. `clovRRightLiftedTransport`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 13 lines (limit 50); all source lines at most 100 characters.

### 64. `clovRRightLiftedTransportIso`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 12 lines (limit 50); all source lines at most 100 characters.

### 65. `clovRRightLiftedTransport_isHomLift`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 15 lines (limit 50); all source lines at most 100 characters.

### 66. `clovRRightLiftedTransport_obj_eq`

- Q1: checked — literal strict projection equality for the named isofibration lift.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 16 lines (limit 50); all source lines at most 100 characters.

### 67. `clovRRightLiftedUnitHom`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 68. `clovRRightLiftedUnitHom_left`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 69. `clovRRightLiftedUnitHom_right`

- Q1: checked — exact object/map/computation or factorization statement for the named construction; no hidden assumptions.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 9 lines (limit 50); all source lines at most 100 characters.

### 70. `clovRRightLiftedTransport_unit`

- Q1: checked — equates the actual transported (co)unit with the normalized square, not an arbitrary square.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — the core already accepts arbitrary factorization data. Removing `adj` would remove the very counit/unit being normalized, while dropping `V`/`U` or the factorization changes the strict-pullback statement; no full WFS or presentability instance is present.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 45 lines (limit 50); all source lines at most 100 characters.

### 71. `clovRRightLiftedP_mem`

- Q1: checked — class membership follows from the named strict transport and accepted image theorem.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — full `h` is retained only for `image_clovL_leftLifted_π₁`/`image_clovR_rightLifted_π₁`; bare `F` does not provide class identification. `adj` is used for transport and `⊤` has no proof premise.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 21 lines (limit 50); all source lines at most 100 characters.

### 72. `clovRRightLiftedFactorization`

- Q1: checked — named functorial factorization and computation/class APIs; no existence-only or stronger-class replacement.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — full `h` is retained only for `image_clovL_leftLifted_π₁`/`image_clovR_rightLifted_π₁`; bare `F` does not provide class identification. `adj` is used for transport and `⊤` has no proof premise.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 15 lines (limit 50); all source lines at most 100 characters.

### 73. `clovRRightLiftedFactorization_Z_obj`

- Q1: checked — named functorial factorization and computation/class APIs; no existence-only or stronger-class replacement.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — full `h` is retained only for `image_clovL_leftLifted_π₁`/`image_clovR_rightLifted_π₁`; bare `F` does not provide class identification. `adj` is used for transport and `⊤` has no proof premise.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 13 lines (limit 50); all source lines at most 100 characters.

### 74. `clovRRightLiftedFactorization_Z_map`

- Q1: checked — named functorial factorization and computation/class APIs; no existence-only or stronger-class replacement.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — full `h` is retained only for `image_clovL_leftLifted_π₁`/`image_clovR_rightLifted_π₁`; bare `F` does not provide class identification. `adj` is used for transport and `⊤` has no proof premise.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 13 lines (limit 50); all source lines at most 100 characters.

### 75. `clovRRightLiftedFactorization_i_app`

- Q1: checked — named functorial factorization and computation/class APIs; no existence-only or stronger-class replacement.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — full `h` is retained only for `image_clovL_leftLifted_π₁`/`image_clovR_rightLifted_π₁`; bare `F` does not provide class identification. `adj` is used for transport and `⊤` has no proof premise.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 10 lines (limit 50); all source lines at most 100 characters.

### 76. `clovRRightLiftedFactorization_p_app`

- Q1: checked — named functorial factorization and computation/class APIs; no existence-only or stronger-class replacement.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — full `h` is retained only for `image_clovL_leftLifted_π₁`/`image_clovR_rightLifted_π₁`; bare `F` does not provide class identification. `adj` is used for transport and `⊤` has no proof premise.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 23 lines (limit 50); all source lines at most 100 characters.

### 77. `clovLLeftLiftedFactorizationChosen`

- Q1: checked — named functorial factorization and computation/class APIs; no existence-only or stronger-class replacement.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — full `h` is retained for the image/class theorem; local presentability and the projection adjoint instance are required to choose the adjunction. Users with an explicit adjunction can use the generalized core instead.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 19 lines (limit 50); all source lines at most 100 characters.

### 78. `clovRRightLiftedFactorizationChosen`

- Q1: checked — named functorial factorization and computation/class APIs; no existence-only or stronger-class replacement.
- Q2: checked — the names, statements, private-helper equivalents, and final assembly were searched as above; no duplicate construction was found.
- Q3: declined — full `h` is retained for the image/class theorem; local presentability and the projection adjoint instance are required to choose the adjunction. Users with an explicit adjunction can use the generalized core instead.
- Q4: checked — ordinary universes are retained; the construction is exercised in `Type 0` directly or through its left/right factorization consumer.
- Q5: checked — declaration span 8 lines (limit 50); all source lines at most 100 characters.
## Exact-head validation (review fixes)

Commit: `2de8e7ccdbb5f82ad5d80c3110f8c4edb041f6e6` on `wfs/cloven-factorization`.
Changed files against base: only `TauCeti/CategoryTheory/MorphismProperty/Cloven.lean` and
`TauCeti/CategoryTheory/MorphismProperty/LiftedFactorization.lean`; +1131/-0. Worktree clean.

* `final2-build.log`: exact-head `lake build --wfail` for both changed modules, 3138 jobs passed.
* `final2-cloven-replay.log`, `final2-lifted-replay.log`: direct warning-fatal source replays.
* `final2-type-zero.log`: ordinary-import arbitrary-factorization and concrete `Type 0` consumers.
* `final2-simp-audit.log`: all 38 new simp computations passed; six also needed kernel `rfl`.
* `final2-axioms.log`: 74 public axiom reports, only `propext`, `Classical.choice`, `Quot.sound`.
* `final2-lint.log`: scoped lint against the exact base passed (190 declarations, 13 environment
  linters, no findings). Baseline-ratcheting output was not treated as a finding.
* `final2-spans.log`: 64 declarations in the new file, maximum span 50; `final2-cloven-spans.log`
  maximum 15. Character-counted lines in both sources are at most 100.
* Prohibition and scope scans passed: no `sorry`, new axioms, `native_decide`, meta/unsafe
  declarations, examples, `set_option`, or §4.1.2/§4.1.3 docstring labels. No full verifier,
  external CI, push, PR, issue, comment, or publication was run.

Committed-source SHA-256:
`5814ea684bdd59e6fa7e5e77c43fc282c39bc35861c7ba1156ceadaa28362245` (`Cloven.lean`)
`863c88587640ef8f15e79bf55933a3fd32c8bd4d9845cf77d867c1ca53772aaf`
(`LiftedFactorization.lean`).

## Coordinator independent validation

The fresh coordinator gate on the same exact clean head independently passed the **3,138-job**
warning-fatal build, both direct source replays, arbitrary-factorization and concrete `Type 0`
consumers, **38 simp checks**, **74 standard-only public axiom reports**, native LocalAxioms
**190/0**, the focused two-module module-system check, and exact-base scoped lint with **190
declarations and zero new findings**. Coordinator spans are Cloven **51/max 15**, Lifted
**64/max 50**, and consumer **18/max 9**. The coordinator consumer is formatting-wrapped only;
its assertions are unchanged and its SHA-256 is
`274d2fb94433d8cfc888dc3cc86b7a3d73fede9ac3170b734d11a023591a076a`.
See `coordinator/run-gate.sh` and the fresh logs.
