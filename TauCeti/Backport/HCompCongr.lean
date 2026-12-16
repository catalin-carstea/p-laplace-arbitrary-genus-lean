/-
Helper (not a Mathlib backport): congruence of composition on the right, to avoid
`congrArg (_ ≫ ·) ...`, whose placeholder old Lean elaborates as depending on the bound variable.
-/
module

public import Mathlib.CategoryTheory.Category.Basic

@[expose] public section

namespace TauCetiBackport

open CategoryTheory

theorem comp_congr_right {C : Type*} [Category C] {X Y Z : C} (f : X ⟶ Y) {g h : Y ⟶ Z}
    (e : g = h) : f ≫ g = f ≫ h := by rw [e]

end TauCetiBackport
