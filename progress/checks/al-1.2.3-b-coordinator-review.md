# AccessibleLimits §1.2.3 Direction B — coordinator acceptance

Accepted `f80c8028a67007e14edf70257a075bedb6a3a5e9` on `al/equifier-presentable`, based on
programme integration `661545c04d8c764ecd85004da8a0da5f110e7a30`. The one-file diff adds only
`TauCeti/CategoryTheory/Presentable/EquifierPresentable.lean`, 577 lines, SHA-256
`c8947a2938a1bf512a8670e07f7f20c4338929487232d4545cd1f11ef382c518`. The worktree is clean and
contains no other TauCeti change.

## Statement and mathematical review

The final public theorem has the canonical `(κ, λ)` hypotheses: regular `κ`, arbitrary infinite
`lam < κ`, both categories `κ`-accessible with `lam`-chain colimits, both functors preserving
`κ`-filtered and `lam`-chain colimits, and only `F` preserving `κ`-presentable objects. For arbitrary
`A`, `X`, presentable `A`, `f : A ⟶ X`, and `hX : equifier φ ψ X`, it returns `Y`, ambient
`κ`-presentability, equifier membership, and `g`, `h` with the exact equation `f = g ≫ h`.
`PresentableFactorization` exposes these data; three identification lemmas and the short existential
corollary are public. There is no hidden `G`-presentability hypothesis, regularity assumption on
`lam`, §1.2.4 accessibility conclusion, or conditional helper substituted for the target.

The proof is Positselski's dense equalizing-chain argument. A presentable source map first factors
through a dense costructured-arrow stage. Presentability of `F` at each stage and the preserved
`G`-colimit choose an equalizing successor. Successors use `extendToSucc`; limit stages use only
`IsCardinalFiltered.cocone`, not unassumed intermediate colimits. `WellOrderInductionData` gives the
global `lam.ord.ToType` chain. The final colimit is `κ`-presentable by the existing `κ`-small
colimit theorem, and preserved-`F` cocone hom-ext together with successor equations and naturality
proves equifier membership. The initial stage supplies the factorization equation. Whole-arrow
comparison avoids unsound dependent-object transports; the earlier failed component-level approach
is recorded by the member, not concealed.

## Independent checks

All checks used the pinned wrapper and exact candidate checkout at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 70 GiB free before the replay.

- Hash-pinned copied source passed `lake env lean -DwarningAsError=true`; its bytes match the
  committed module exactly. Empty log: `al-1.2.3-b-coordinator-direct-warning-fatal.log`.
- `lake build TauCeti.CategoryTheory.Presentable.EquifierPresentable` passed **2,594 jobs**.
- The ordinary-import identity consumer passed warning-fatal and exercised public presentability,
  equifier-membership, and exact factorization lemmas. All three principal axiom reports contain
  only `propext`, `Classical.choice`, and `Quot.sound`.
- Native LocalAxioms checked **246 compiled declarations, zero violations** on the fresh candidate
  artifacts.
- Coordinator's independent scan counted 51 declarations, with maximum raw declaration-to-
  declaration span **46 lines** and maximum source width **100 Unicode columns**. No `sorry`, new
  axiom, `native_decide`, `set_option`, or anonymous example occurs. `git diff --check` passed.
- Six exact target artifact parts and their hashes are preserved under
  `.scratch/coordinator-review-smxz0wx69-m2/`; coordinator logs are copied beside this review.

This is selected local acceptance, not full verification, a delivery selection, or external CI.
Direction A remains active in `smxz0wx69`. No full verifier, push, PR, issue, comment, or
publication is claimed. Accepted at 2026-12-22T19:44:05Z.
