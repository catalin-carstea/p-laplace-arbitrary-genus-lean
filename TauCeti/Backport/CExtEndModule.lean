-- Backport of the `End` section of `Mathlib/Algebra/Homology/DerivedCategory/Ext/Linear.lean` from
-- Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727: `Ext.smulEndRight`, `Ext.smul_end_def`,
-- `Ext.mk₀_end_smul`, `Ext.comp_end_smul`, `Ext.moduleEndRight`. These are missing from the
-- project's Mathlib 2ddf59c8. Definitions, statements and proofs copied.
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

@[expose] public section

universe w v u

namespace CategoryTheory

namespace Abelian

namespace Ext

section End

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {A G : C} {n : ℕ}

noncomputable instance smulEndRight : SMul (End G) (Ext A G n) where
  smul r x := x.comp (mk₀ r.asHom) (add_zero n)

lemma smul_end_def (r : End G) (x : Ext A G n) : r • x = x.comp (mk₀ r.asHom) (add_zero n) := rfl

lemma mk₀_end_smul {A G : C} (r : End G) (f : A ⟶ G) :
    mk₀ (r • f) = r • mk₀ f := by
  rw [smul_end_def, End.smul_right, mk₀_comp_mk₀]

@[simp]
lemma comp_end_smul {X Y G : C} {a b : ℕ} (α : Ext X Y a) (β : Ext Y G b)
    {c : ℕ} (h : a + b = c) (r : End G) :
    α.comp (r • β) h = r • α.comp β h := by
  rw [smul_end_def, smul_end_def, comp_assoc_of_third_deg_zero]

attribute [local simp] smul_end_def in
noncomputable instance moduleEndRight : Module (End G) (Ext A G n) where
  one_smul x := by simp
  mul_smul r s x := by simp
  smul_zero r := by simp
  zero_smul x := by simp
  smul_add r x y := by simp
  add_smul r s x := by simp [mk₀_add]

end End

end Ext

end Abelian

end CategoryTheory
