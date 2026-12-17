import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory Limits

#synth Category (ℕ → Type)
#synth Category (ℕ → Type 0)

example {A B : ℕ → Type} (f : ∀ n, A n → B n) : A ⟶ B := f

example : (fun _ : ℕ => PUnit.{1}) ⟶ (fun _ : ℕ => PUnit.{1}) :=
  fun _ => id

set_option pp.all true in
#synth Category (ℕ → Type)
