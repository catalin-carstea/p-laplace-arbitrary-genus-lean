import SurfaceDiskOrientation
import EuclideanComplexForm
noncomputable section
set_option maxHeartbeats 4000000
open Set MeasureTheory TauCeti Complex Filter
open scoped Manifold ContDiff Real Topology
namespace PLaplaceGenus
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

-- A localized coefficient with the same annulus reading contributes the oriented winding.
omit [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem InteriorCoordinateDisk.chartIntegral_eq_local_winding
    {x : M} (d : InteriorCoordinateDisk x) (hd : d.chart = chartAt (EuclideanHalfSpace 2) x)
    (l : Manifold.OrientationLift (𝓡∂ 2) M (Fin 2))
    (β : RoughForm (𝓡∂ 2) M ℝ 2)
    (hβ : _root_.tsupport (α := E₂ [⋀^Fin 2]→L[ℝ] ℝ) β ⊆ d.openDisk)
    (G : ℂ → ℂ) (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hG : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 2 G z)
    (hG0 : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, G z ≠ 0)
    (ψ : ℂ → ℝ)
    (hψ : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 1 ψ z)
    (hψ0 : ∀ z, ‖z - z₀‖ ≤ a → ψ z = 0)
    (hψ1 : ∀ z, b ≤ ‖z - z₀‖ → ψ z = 1)
    (hzero : ∀ y : E₂, y ∉ euclideanTwoToComplex ⁻¹' {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} →
      β.signedInChartAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis x (fun _ => 1) y = 0)
    (hread : ∀ y : E₂, y ∈ euclideanTwoToComplex ⁻¹' {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} →
      β.signedInChartAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis x (fun _ => 1) y =
        extDeriv (fun v => (ψ (euclideanTwoToComplex v) •
          (planarAngularForm (G (euclideanTwoToComplex v))).compContinuousLinearMap
            (fderiv ℝ G (euclideanTwoToComplex v))).compContinuousLinearMap
              euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap) y
          ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1]) :
    ∃ (F : ℝ → Circle) (z : Circle) (γ : Path z z),
      (∀ t, (F t : ℂ) = G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi)) /
        ‖G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi))‖) ∧
      (∀ t : ↥unitInterval, γ t = F t) ∧
      l.chartIntegral β x =
        (_root_.Orientation.signBasis l.modelOrientation (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℝ) *
          (l.signAt x x : ℝ) * ((2 * Real.pi) * (circleWinding γ : ℝ)) := by
  obtain ⟨F, z, γ, hF, hγ, hi⟩ := euclideanTwo_localCutoff_integral_eq_normalized_index
    G z₀ ha hab hG hG0 ψ hψ hψ0 hψ1
  refine ⟨F, z, γ, hF, hγ, ?_⟩
  rw [d.chartIntegral_eq_center_sign hd l β hβ]
  congr 1
  calc
    _ = ∫ y in euclideanTwoToComplex ⁻¹' {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        β.signedInChartAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis x (fun _ => 1) y :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = _ := by
      rw [← hi]
      apply setIntegral_congr_fun
      · exact euclideanTwoToComplex.continuous.measurable
          ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable
            (measurableSet_Ici.inter measurableSet_Iic))
      · exact hread

-- Actual surface cutoff readings agree with the complex-coordinate pullback.
omit [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
theorem surfaceAngular_signedCoefficient_eq_complexCutoff
    (f : M → ℂ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f) (ψ : M → ℝ)
    (hφ : IsSmoothForm (𝓡∂ 2) 1 (fun x => ψ x • surfaceAngularForm f x))
    (β : RoughForm (𝓡∂ 2) M ℝ 2) (x : M) {y : E₂}
    (hy : y ∈ interior (extChartAt (𝓡∂ 2) x).target)
    (hβ : β ((extChartAt (𝓡∂ 2) x).symm y) =
      mextDeriv (fun x => ψ x • surfaceAngularForm f x) ((extChartAt (𝓡∂ 2) x).symm y))
    (G : ℂ → ℂ) (χ : ℂ → ℝ)
    (hG : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ G (euclideanTwoToComplex z))
    (hfcoord : (fun z => f ((extChartAt (𝓡∂ 2) x).symm z)) =ᶠ[𝓝 y]
      (fun z => G (euclideanTwoToComplex z)))
    (hψcoord : (fun z => ψ ((extChartAt (𝓡∂ 2) x).symm z)) =ᶠ[𝓝 y]
      (fun z => χ (euclideanTwoToComplex z))) :
    β.signedInChartAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis x (fun _ => 1) y =
      extDeriv (fun v => (χ (euclideanTwoToComplex v) •
        (planarAngularForm (G (euclideanTwoToComplex v))).compContinuousLinearMap
          (fderiv ℝ G (euclideanTwoToComplex v))).compContinuousLinearMap
            euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap) y
        ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] := by
  rw [RoughForm.signedInChartAt_one, indicator_of_mem (interior_subset hy)]
  have hb : β.inChartAt x y = (mextDeriv (fun x => ψ x • surfaceAngularForm f x)).inChartAt x y := by
    ext v
    simp only [RoughForm.inChartAt_apply]
    rw [hβ]
  rw [hb, surfaceAngularCutoff_inChartAt_extDeriv hf ψ hφ x hy]
  have he : extDeriv (fun z => ψ ((extChartAt (𝓡∂ 2) x).symm z) •
      (planarAngularForm (f ((extChartAt (𝓡∂ 2) x).symm z))).compContinuousLinearMap
        (fderiv ℝ (f ∘ (extChartAt (𝓡∂ 2) x).symm) z)) y =
    extDeriv (fun z => χ (euclideanTwoToComplex z) •
      (planarAngularForm (G (euclideanTwoToComplex z))).compContinuousLinearMap
        (fderiv ℝ (fun v : E₂ => G (euclideanTwoToComplex v)) z)) y := by
    apply Filter.EventuallyEq.extDeriv_eq
    filter_upwards [hfcoord, hψcoord, (hfcoord.fderiv (𝕜 := ℝ))] with z hz hχ hd
    change fderiv ℝ (f ∘ (extChartAt (𝓡∂ 2) x).symm) z = _ at hd
    rw [hz, hχ, hd]
  rw [he, euclideanTwo_cutoff_pullback_extDeriv G χ hG]
  congr 1
  funext i
  fin_cases i <;> rfl

-- The complex reading of a smooth surface function is smooth at interior chart points.
omit [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
theorem surfaceChart_complexReading_contDiffAt
    (f : M → ℂ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f) (x : M) {y : E₂}
    (hy : y ∈ interior (extChartAt (𝓡∂ 2) x).target) :
    ContDiffAt ℝ 2
      (fun w : ℂ => f ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w)))
      (euclideanTwoToComplex y) := by
  have hs : (extChartAt (𝓡∂ 2) x).target ∈ 𝓝 y :=
    mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset
  have hj : ContMDiffAt 𝓘(ℝ, E₂) (𝓡∂ 2) 2 (extChartAt (𝓡∂ 2) x).symm y :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡∂ 2) (n := 2) x (interior_subset hy))).contMDiffAt hs
  have hc : ContDiffAt ℝ 2 (fun z : E₂ => f ((extChartAt (𝓡∂ 2) x).symm z)) y :=
    ((hf _).comp y hj).contDiffAt
  have hc' : ContDiffAt ℝ 2 (fun z : E₂ => f ((extChartAt (𝓡∂ 2) x).symm z))
      (euclideanTwoToComplex.symm (euclideanTwoToComplex y)) := by simpa using hc
  have hh := hc'.comp (euclideanTwoToComplex y)
    euclideanTwoToComplex.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  simpa only [euclideanTwoToComplex.symm_apply_apply, Function.comp_def] using hh

#print axioms surfaceChart_complexReading_contDiffAt
-- The coordinate functions are obtained directly from the surface chart.
omit [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
theorem surfaceAngular_signedCoefficient_eq_canonicalComplexCutoff
    (f : M → ℂ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f) (ψ : M → ℝ)
    (hφ : IsSmoothForm (𝓡∂ 2) 1 (fun x => ψ x • surfaceAngularForm f x))
    (β : RoughForm (𝓡∂ 2) M ℝ 2) (x : M) {y : E₂}
    (hy : y ∈ interior (extChartAt (𝓡∂ 2) x).target)
    (hβ : β ((extChartAt (𝓡∂ 2) x).symm y) =
      mextDeriv (fun x => ψ x • surfaceAngularForm f x) ((extChartAt (𝓡∂ 2) x).symm y))
    :
    let G := fun w : ℂ => f ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w))
    let χ := fun w : ℂ => ψ ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w))
    β.signedInChartAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis x (fun _ => 1) y =
      extDeriv (fun v => (χ (euclideanTwoToComplex v) •
        (planarAngularForm (G (euclideanTwoToComplex v))).compContinuousLinearMap
          (fderiv ℝ G (euclideanTwoToComplex v))).compContinuousLinearMap
            euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap) y
        ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] := by
  have hG : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ
      (fun w : ℂ => f ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w)))
      (euclideanTwoToComplex z) := by
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    exact (surfaceChart_complexReading_contDiffAt f hf x hz).differentiableAt (by norm_num)
  dsimp only
  apply surfaceAngular_signedCoefficient_eq_complexCutoff f hf ψ hφ β x hy hβ
    (fun w => f ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w)))
    (fun w => ψ ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w))) hG
  · exact Filter.Eventually.of_forall (fun z => by simp)
  · exact Filter.Eventually.of_forall (fun z => by simp)

#print axioms surfaceAngular_signedCoefficient_eq_canonicalComplexCutoff
#print axioms surfaceAngular_signedCoefficient_eq_complexCutoff
#print axioms InteriorCoordinateDisk.chartIntegral_eq_local_winding
end PLaplaceGenus
