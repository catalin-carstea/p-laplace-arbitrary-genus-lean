import BoundaryNaturalDistortionComplex
import BoundaryChartPairGrowthContinuity

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal InnerProductSpace ContDiff

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev F := WithLp 2 (ℝ × ℝ)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
private abbrev N₀ : F := WithLp.toLp 2 (1, 0)
private abbrev N₁ : F := WithLp.toLp 2 (0, 1)

private theorem chartNormalBasis₀ : chartToNormalPlane.symm N₀ = e 0 := by
  apply chartToNormalPlane.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  change ((1 : ℝ), (0 : ℝ)) = ((e 0) 0, (e 0) 1)
  simp [EuclideanSpace.basisFun_apply]

private theorem chartNormalBasis₁ : chartToNormalPlane.symm N₁ = e 1 := by
  apply chartToNormalPlane.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  change ((0 : ℝ), (1 : ℝ)) = ((e 1) 0, (e 1) 1)
  simp [EuclideanSpace.basisFun_apply]

/-- A weak chart differential and the scalar gradients of its transported
normal/tangent components have the same signed Wirtinger readout. -/
theorem boundaryNaturalWirtinger_of_chartDifferential
    (D : E →L[ℝ] E) (A B : F)
    (ha : ∀ w : F, inner ℝ A w = (chartToNormalPlane (D (chartToNormalPlane.symm w))).fst)
    (hb : ∀ w : F, inner ℝ B w = (chartToNormalPlane (D (chartToNormalPlane.symm w))).snd) :
    boundaryNaturalWirtinger A B = (chartDerivativeZ D, chartDerivativeBarZ D) := by
  have h0 (x : F) : inner ℝ x N₀ = x.fst := by simp [N₀, WithLp.prod_inner_apply]
  have h1 (x : F) : inner ℝ x N₁ = x.snd := by simp [N₁, WithLp.prod_inner_apply]
  have hA₀ := ha N₀
  have hB₀ := hb N₀
  have hA₁ := ha N₁
  have hB₁ := hb N₁
  rw [h0, chartNormalBasis₀] at hA₀ hB₀
  rw [h1, chartNormalBasis₁] at hA₁ hB₁
  unfold boundaryNaturalWirtinger chartDerivativeZ chartDerivativeBarZ
  rw [hA₀, hB₀, hA₁, hB₁, conjugateChartIso_apply, conjugateChartIso_apply]
  rfl

/-- Initial natural-gradient Wirtinger ellipticity implies the signed
distortion bound with value growth required by the shear. -/
theorem exists_boundaryNaturalDistortion_of_chart_beltrami {k d : ℝ}
    (hk : 0 ≤ k) (hk' : k < 1) (hd : 0 ≤ d) :
    ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧
      ∀ (D : E →L[ℝ] E) (a b : ℝ) (A B : F),
        boundaryNaturalWirtinger A B = (chartDerivativeZ D, chartDerivativeBarZ D) →
        ‖chartDerivativeBarZ D‖ ≤ k * ‖chartDerivativeZ D‖ +
          d * ‖conjugateChartIso (boundaryPairToChart a b)‖ →
        boundaryNaturalDistortion K C a b A B := by
  obtain ⟨K, C, hK, hC, hKc⟩ := exists_beltrami_distortion_constants hk hk' hd
  refine ⟨2 * K, 2 * C, by positivity, by positivity, ?_⟩
  intro D a b A B hD hJ
  have hVal : conjugateChartIso (boundaryPairToChart a b) = Complex.mk a (-b) := by
    rw [conjugateChartIso_apply]
    rfl
  have hN : ‖conjugateChartIso (boundaryPairToChart a b)‖ ≤ 1 + |a| + |b| := by
    rw [hVal]
    have heq : Complex.mk a (-b) = (a : ℂ) + (-b : ℝ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [heq]
    have hh := norm_add_le (a : ℂ) ((-b : ℝ) * Complex.I)
    simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_neg] at hh
    linarith
  have hJ' := hJ.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hN hd))
  have h := hKc ‖chartDerivativeZ D‖ ‖chartDerivativeBarZ D‖ (1 + |a| + |b|)
    (norm_nonneg _) (norm_nonneg _) (by positivity) hJ'
  have hE := boundaryNaturalWirtinger_energy A B
  have hDet := boundaryNaturalWirtinger_jacobian A B
  rw [hD] at hE hDet
  unfold boundaryNaturalDistortion
  rw [← hE, ← hDet]
  linarith only [h]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_boundaryNaturalDistortion_of_chart_beltrami
