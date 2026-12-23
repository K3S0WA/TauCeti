### 2.3 Homotopy extension and uniqueness

**2.3.1.** Prove: for a cofibration `i : A ⟶ B` between cofibrant objects, a fibrant `X`, a map `f : A ⟶ X`
and a map `B ⟶ X` in the homotopy category restricting to the class of `f`, there is `g : B ⟶ X` in that
class with `i ≫ g = f`. Dual statement. (HTT, Prop. A.2.3.1.)

*Needs:* Mathlib `bijective_leftHomotopyClassToHom`, `Cylinder`.

**2.3.2.** Prove: two model structures on a category with the same cofibrations and the same fibrant objects
have the same weak equivalences, hence coincide. (Joyal, *The theory of quasi-categories and its
applications*, Prop. E.1.10.)

*Proof route.* The trivial fibrations are determined by the cofibrations, hence so are the cylinders whose
inclusion is a cofibration and whose projection is a trivial fibration; for a cofibrant source and a
fibrant target any one of these cylinders detects the homotopy relation on maps. A map between cofibrant
objects is a weak equivalence exactly when it induces bijections on homotopy classes of maps into every
