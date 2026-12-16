import ReflectionWeakProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open Filter Set MeasureTheory
open scoped Topology
namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]

/-- The C¹ reflected function has its classical first directional derivative
as its weak first derivative on the product. -/
theorem normalReflection_weak_first (u φ : ℝ × E → ℝ) (d : ℝ × E)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) :
    (∫ z, normalReflection u z * directionalDeriv d φ z ∂(volume.prod ν)) =
      -(∫ z, directionalDeriv d (normalReflection u) z * φ z ∂(volume.prod ν)) := by
  let F := normalReflection u
  let D := directionalDeriv d F
  let Q := directionalDeriv d φ
  have hF : ContDiff ℝ 1 F := normalReflection_contDiff_one u hu
  have hD : Continuous D := by
    have hh := (hF.fderiv_right (m := 0) (by simp)).continuous
    change Continuous (fun z => (fderiv ℝ F z) d)
    exact (ContinuousLinearMap.apply ℝ ℝ d).continuous.comp hh
  have hQ : Continuous Q := (directionalDeriv_smooth d φ hφ).continuous
  have hcQ : HasCompactSupport Q := hcφ.fderiv_apply ℝ d
  have hFφ : Integrable (fun z => F z * φ z) (volume.prod ν) :=
    (hF.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  have hFQ : Integrable (fun z => F z * Q z) (volume.prod ν) :=
    (hF.continuous.mul hQ).integrable_of_hasCompactSupport hcQ.mul_left
  have hDφ : Integrable (fun z => D z * φ z) (volume.prod ν) :=
    (hD.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  have hline (z : ℝ × E) : HasLineDerivAt ℝ F (D z) z d :=
    ((hF.differentiable (by simp)) z).hasFDerivAt.hasLineDerivAt d
  have hφline (z : ℝ × E) : HasLineDerivAt ℝ φ (Q z) z d :=
    ((hφ.differentiable (by simp)) z).hasFDerivAt.hasLineDerivAt d
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume.prod ν) (v := d) (B := ContinuousLinearMap.mul ℝ ℝ)
    hDφ hFQ hFφ (fun z _ => hline z) (fun z _ => hφline z)

#print axioms normalReflection_weak_first

/-- A piecewise-smooth function differentiates weakly along every tangential
direction without an interface term, even before the branches are matched. -/
theorem paste_weak_tangential_derivative (f g φ : ℝ × E → ℝ) (v : E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    (∫ z, ({z : ℝ × E | 0 < z.1}.piecewise f g z) * directionalDeriv (0,v) φ z ∂(volume.prod ν)) =
      -(∫ z, ({z : ℝ × E | 0 < z.1}.piecewise (directionalDeriv (0,v) f) (directionalDeriv (0,v) g) z) * φ z ∂(volume.prod ν)) := by
  classical
  let S : Set (ℝ × E) := {z | 0 < z.1}
  let F := S.piecewise f g
  let D := S.piecewise (directionalDeriv (0,v) f) (directionalDeriv (0,v) g)
  let Q := directionalDeriv (0,v) φ
  have hS : MeasurableSet S := isOpen_lt continuous_const continuous_fst |>.measurableSet
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := directionalDeriv_smooth _ φ hφ
  have hcQ : HasCompactSupport Q := hcφ.fderiv_apply ℝ (0,v)
  have hfi : Integrable (f * φ) (volume.prod ν) := (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  have hgi : Integrable (g * φ) (volume.prod ν) := (hg.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  have hfq : Integrable (f * Q) (volume.prod ν) := (hf.continuous.mul hQ.continuous).integrable_of_hasCompactSupport hcQ.mul_left
  have hgq : Integrable (g * Q) (volume.prod ν) := (hg.continuous.mul hQ.continuous).integrable_of_hasCompactSupport hcQ.mul_left
  have hdf : Integrable (directionalDeriv (0,v) f * φ) (volume.prod ν) :=
    ((directionalDeriv_smooth _ f hf).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  have hdg : Integrable (directionalDeriv (0,v) g * φ) (volume.prod ν) :=
    ((directionalDeriv_smooth _ g hg).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  have hpaste (a b c : ℝ × E → ℝ) : (fun z => S.piecewise a b z * c z) = S.piecewise (a*c) (b*c) := by
    funext z
    by_cases hz : z ∈ S <;> simp [hz]
  have hFφ : Integrable (fun z => F z * φ z) (volume.prod ν) := by
    change Integrable (fun z => S.piecewise f g z * φ z) _
    rw [hpaste]
    exact Integrable.piecewise hS.nullMeasurableSet hfi.integrableOn hgi.integrableOn
  have hFQ : Integrable (fun z => F z * Q z) (volume.prod ν) := by
    change Integrable (fun z => S.piecewise f g z * Q z) _
    rw [hpaste]
    exact Integrable.piecewise hS.nullMeasurableSet hfq.integrableOn hgq.integrableOn
  have hDφ : Integrable (fun z => D z * φ z) (volume.prod ν) := by
    change Integrable (fun z => S.piecewise (directionalDeriv (0,v) f) (directionalDeriv (0,v) g) z * φ z) _
    rw [hpaste]
    exact Integrable.piecewise hS.nullMeasurableSet hdf.integrableOn hdg.integrableOn
  have hline (z : ℝ × E) : HasLineDerivAt ℝ F (D z) z (0,v) := by
    by_cases hz : 0 < z.1
    · have h := ((hf.differentiable (by simp)) z).hasFDerivAt.hasLineDerivAt (0,v)
      change HasDerivAt (fun t : ℝ => f (z + t • (0,v))) (directionalDeriv (0,v) f z) 0 at h
      have he : (fun t : ℝ => F (z + t • (0,v))) = fun t => f (z + t • (0,v)) := by
        funext t
        simp [F, S, hz]
      change HasDerivAt (fun t : ℝ => F (z + t • (0,v))) (D z) 0
      rw [he]
      simpa [D, S, hz] using h
    · have h := ((hg.differentiable (by simp)) z).hasFDerivAt.hasLineDerivAt (0,v)
      change HasDerivAt (fun t : ℝ => g (z + t • (0,v))) (directionalDeriv (0,v) g z) 0 at h
      have he : (fun t : ℝ => F (z + t • (0,v))) = fun t => g (z + t • (0,v)) := by
        funext t
        simp [F, S, hz]
      change HasDerivAt (fun t : ℝ => F (z + t • (0,v))) (D z) 0
      rw [he]
      simpa [D, S, hz] using h
  have hφline (z : ℝ × E) : HasLineDerivAt ℝ φ (Q z) z (0,v) :=
    ((hφ.differentiable (by simp)) z).hasFDerivAt.hasLineDerivAt (0,v)
  have hb := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume.prod ν) (v := (0,v)) (B := ContinuousLinearMap.mul ℝ ℝ)
    hDφ hFQ hFφ (fun z _ => hline z) (fun z _ => hφline z)
  exact hb

/-- Every tangential weak derivative of every first derivative of the
normal reflection is the corresponding piecewise classical second derivative. -/
theorem normalReflection_weak_mixed_tangential (u φ : ℝ × E → ℝ) (d : ℝ × E) (v : E)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) :
    (∫ z, directionalDeriv d (normalReflection u) z * directionalDeriv (0,v) φ z ∂(volume.prod ν)) =
      -(∫ z, ({z : ℝ × E | 0 < z.1}.piecewise
        (directionalDeriv (0,v) (directionalDeriv d u))
        (directionalDeriv (0,v) (directionalDeriv d (normalReflectedBranch u))) z) * φ z ∂(volume.prod ν)) := by
  have hbranch : ContDiff ℝ (⊤ : ℕ∞) (normalReflectedBranch u) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun z => 3 * u (normalScale E (-1) z) - 2 * u (normalScale E (-2) z))
    exact (contDiff_const.mul (hu.comp (normalScale E (-1)).contDiff)).sub
      (contDiff_const.mul (hu.comp (normalScale E (-2)).contDiff))
  rw [normalReflection_directional_piecewise u hu d]
  exact paste_weak_tangential_derivative (directionalDeriv d u) (directionalDeriv d (normalReflectedBranch u)) φ v
    (directionalDeriv_smooth d u hu) (directionalDeriv_smooth d _ hbranch) hφ hcφ

#print axioms normalReflection_weak_mixed_tangential
#print axioms paste_weak_tangential_derivative
end PLaplaceGenus
