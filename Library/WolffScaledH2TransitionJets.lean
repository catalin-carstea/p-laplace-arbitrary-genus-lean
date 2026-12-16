import Proof.WolffCompositionJet
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Lp.PiLp

noncomputable section

open Function Set InnerProductSpace
open scoped ContDiff Gradient

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Compose two reads with bounded first derivatives and bounded second
derivatives after multiplication by the same wavelength. -/
theorem scaledH2_compJetBounds
    {β g : E → E} {S T : Set E} {x : E}
    (hS : IsOpen S) (hT : IsOpen T) (hmap : MapsTo β S T) (hx : x ∈ S)
    (hβ : ContDiffOn ℝ 3 β S) (hg : ContDiffOn ℝ 3 g T)
    {h L A : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hb₁ : ‖iteratedFDeriv ℝ 1 β x‖ ≤ A)
    (hb₂ : h * ‖iteratedFDeriv ℝ 2 β x‖ ≤ A)
    (hg₁ : ‖iteratedFDeriv ℝ 1 g (β x)‖ ≤ L)
    (hg₂ : h * ‖iteratedFDeriv ℝ 2 g (β x)‖ ≤ L) :
    ‖fderiv ℝ (g ∘ β) x‖ ≤ L * A ∧
      ∀ i j : Fin 2, let a (y : E) := (fderiv ℝ (g ∘ β) y (e j)) i
        |a x| ≤ L * A ∧ h * ‖∇ a x‖ ≤ L * A + L * A^2 := by
  have hcomp := norm_iteratedFDerivWithin_comp_three hβ hg hS.uniqueDiffOn hT.uniqueDiffOn hmap hx
  simp only [iteratedFDerivWithin_of_isOpen _ hS hx,
    iteratedFDerivWithin_of_isOpen _ hT (hmap hx)] at hcomp
  have hD₁ : ‖fderiv ℝ (g ∘ β) x‖ ≤ L * A := by
    rw [← norm_iteratedFDeriv_one]
    exact hcomp.1.trans (mul_le_mul hg₁ hb₁ (norm_nonneg _) hL)
  have hD₂ : h * ‖iteratedFDeriv ℝ 2 (g ∘ β) x‖ ≤ L * A + L * A^2 := by
    calc
      _ ≤ h * (‖iteratedFDeriv ℝ 1 g (β x)‖ * ‖iteratedFDeriv ℝ 2 β x‖ +
        ‖iteratedFDeriv ℝ 2 g (β x)‖ * ‖iteratedFDeriv ℝ 1 β x‖^2) :=
          mul_le_mul_of_nonneg_left hcomp.2.1 hh.le
      _ = ‖iteratedFDeriv ℝ 1 g (β x)‖ * (h * ‖iteratedFDeriv ℝ 2 β x‖) +
        (h * ‖iteratedFDeriv ℝ 2 g (β x)‖) * ‖iteratedFDeriv ℝ 1 β x‖^2 := by ring
      _ ≤ _ := add_le_add (mul_le_mul hg₁ hb₂ (by positivity) hL)
        (mul_le_mul hg₂ (pow_le_pow_left₀ (norm_nonneg _) hb₁ 2) (sq_nonneg _) hL)
  refine ⟨hD₁, fun i j => ⟨?_,?_⟩⟩
  · change |(fderiv ℝ (g ∘ β) x (e j)) i| ≤ _
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans
      ((by simpa using (fderiv ℝ (g ∘ β) x).le_opNorm (e j) :
        ‖(fderiv ℝ (g ∘ β) x) (e j)‖ ≤ ‖fderiv ℝ (g ∘ β) x‖).trans hD₁)
  · let T₀ : (E →L[ℝ] E) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ E (e j))
    have hT₀ : ‖T₀‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro f
      change ‖f (e j) i‖ ≤ 1 * ‖f‖
      exact (PiLp.norm_apply_le _ _).trans (by simpa using f.le_opNorm (e j))
    let f := g ∘ β
    have hf : ContDiffOn ℝ 3 f S := hg.comp hβ hmap
    have hDiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (((hf.contDiffAt (hS.mem_nhds hx)).fderiv_right (m := 2) (by norm_num))).differentiableAt (by norm_num)
    change h * ‖∇ (T₀ ∘ fderiv ℝ f) x‖ ≤ _
    have hD : fderiv ℝ (T₀ ∘ fderiv ℝ f) x = T₀.comp (fderiv ℝ (fderiv ℝ f) x) :=
      (T₀.hasFDerivAt.comp x hDiff.hasFDerivAt).fderiv
    have hEq : ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    unfold gradient
    rw [LinearIsometryEquiv.norm_map,hD]
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hh.le).trans ?_
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hT₀) hh.le).trans hD₂

/-- In a composition, a fixed smooth reference read incurs no loss of
wavelength. The second jet of the moving inner read is already scaled. -/
theorem scaledH2_transitionJetBounds
    {β g : E → E} {S T : Set E} {x : E}
    (hS : IsOpen S) (hT : IsOpen T) (hmap : MapsTo β S T) (hx : x ∈ S)
    (hβ : ContDiffOn ℝ 3 β S) (hg : ContDiffOn ℝ 3 g T)
    {h L A : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (hL : 0 ≤ L)
    (hb₁ : ‖iteratedFDeriv ℝ 1 β x‖ ≤ A)
    (hb₂ : h * ‖iteratedFDeriv ℝ 2 β x‖ ≤ A)
    (hg₁ : ‖iteratedFDeriv ℝ 1 g (β x)‖ ≤ L)
    (hg₂ : ‖iteratedFDeriv ℝ 2 g (β x)‖ ≤ L) :
    ‖fderiv ℝ (g ∘ β) x‖ ≤ L * A ∧
      ∀ i j : Fin 2, let a (y : E) := (fderiv ℝ (g ∘ β) y (e j)) i
        |a x| ≤ L * A ∧ h * ‖∇ a x‖ ≤ L * A + L * A^2 :=
  scaledH2_compJetBounds hS hT hmap hx hβ hg hh hL hb₁ hb₂ hg₁
    ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans hg₂)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.scaledH2_compJetBounds
#print axioms PLaplaceGenus.Wolff.scaledH2_transitionJetBounds
