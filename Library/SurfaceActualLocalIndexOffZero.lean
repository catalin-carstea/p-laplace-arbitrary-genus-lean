import SurfaceAngularChartOffZero
noncomputable section
set_option maxHeartbeats 4000000
open Set Filter Metric TauCeti MeasureTheory Complex
open scoped Manifold ContDiff Topology Real
namespace PLaplaceGenus
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

omit [T2Space M] in
theorem InteriorCoordinateDisk.chartIntegral_eq_actual_local_winding_offZero
    {x : M} (d : InteriorCoordinateDisk x)
    (hd : d.chart = chartAt (EuclideanHalfSpace 2) x)
    (l : Manifold.OrientationLift (𝓡∂ 2) M (Fin 2))
    (f : M → ℂ) (hfcont : Continuous f)
    (hf : ∀ x, f x ≠ 0 → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f x)
    (hisol : ∀ z ∈ d.closedDisk, f z = 0 → z = x)
    {W : Set M} (ψ : M → ℝ) (hψsmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 ψ)
    (hψ1 : ∀ z ∉ W, ψ z = 1)
    (hφ : IsSmoothForm (𝓡∂ 2) 1 (fun z => ψ z • surfaceAngularForm f z))
    (β : RoughForm (𝓡∂ 2) M ℝ 2)
    (hsd : _root_.tsupport (α := E₂ [⋀^Fin 2]→L[ℝ] ℝ) β ⊆ d.openDisk)
    (hsW : _root_.tsupport (α := E₂ [⋀^Fin 2]→L[ℝ] ℝ) β ⊆ closure W)
    (hread : ∀ z ∈ d.openDisk, β z = mextDeriv (fun w => ψ w • surfaceAngularForm f w) z)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < d.radius)
    (himage : (extChartAt (𝓡∂ 2) x) '' (closure W ∩ d.closedDisk) ⊆
      ball ((extChartAt (𝓡∂ 2) x) x) b)
    (hψ0 : ∀ y : E₂, dist y ((extChartAt (𝓡∂ 2) x) x) ≤ a →
      ψ ((extChartAt (𝓡∂ 2) x).symm y) = 0) :
    let G := fun w : ℂ => f ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w))
    let z₀ := euclideanTwoToComplex ((extChartAt (𝓡∂ 2) x) x)
    ∃ (F : ℝ → Circle) (z : Circle) (γ : Path z z),
      (∀ t, (F t : ℂ) = G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi)) /
        ‖G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi))‖) ∧
      (∀ t : ↥unitInterval, γ t = F t) ∧
      l.chartIntegral β x =
        (_root_.Orientation.signBasis l.modelOrientation (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℝ) *
          (l.signAt x x : ℝ) * ((2 * Real.pi) * (circleWinding γ : ℝ)) := by
  let J := extChartAt (𝓡∂ 2) x
  let z₀ := euclideanTwoToComplex (J x)
  let G := fun w : ℂ => f (J.symm (euclideanTwoToComplex.symm w))
  let χ := fun w : ℂ => ψ (J.symm (euclideanTwoToComplex.symm w))
  have hbpos : 0 < b := lt_trans ha hab
  have hχ : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 1 χ z := by
    intro z hz
    have h := d.complex_point_in_disk hd hb hz.2
    have hh := surfaceChart_realReading_contDiffAt ψ hψsmooth x h.1
    simpa only [χ, J, euclideanTwoToComplex.apply_symm_apply] using hh
  have hG0 : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, G z ≠ 0 := by
    intro z hz hz0
    have hp := (d.complex_point_in_disk hd hb hz.2).2
    have heq := hisol _ (d.openDisk_subset_closedDisk hp) hz0
    have ht : euclideanTwoToComplex.symm z ∈ J.target := interior_subset (d.complex_point_in_disk hd hb hz.2).1
    have hzy : euclideanTwoToComplex.symm z = J x := by
      rw [← heq, J.right_inv ht]
    have hzz : z = z₀ := by
      have hh := congrArg euclideanTwoToComplex hzy
      simpa only [euclideanTwoToComplex.apply_symm_apply, z₀] using hh
    have hz1 := hz.1
    rw [hzz, sub_self, norm_zero] at hz1
    exact (not_le_of_gt ha) hz1
  have hG : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 2 G z := by
    intro z hz
    have h := d.complex_point_in_disk hd hb hz.2
    have hh := surfaceChart_complexReading_contDiffAt_of_contMDiffAt f x (hf _ (hG0 z hz)) h.1
    simpa only [G, J, euclideanTwoToComplex.apply_symm_apply] using hh
  have hχ0 : ∀ θ, χ (circleMap z₀ a θ) = 0 := by
    intro θ
    apply hψ0
    have hdist := euclideanTwoToComplex.isometry.dist_eq
      (euclideanTwoToComplex.symm (circleMap z₀ a θ)) (J x)
    simp only [euclideanTwoToComplex.apply_symm_apply] at hdist
    change dist (circleMap z₀ a θ) z₀ =
      dist (euclideanTwoToComplex.symm (circleMap z₀ a θ)) (J x) at hdist
    have hdist' : dist (euclideanTwoToComplex.symm (circleMap z₀ a θ)) (J x) = a := by
      simpa only [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg ha.le] using hdist.symm
    exact hdist'.le
  have hχ1 : ∀ θ, χ (circleMap z₀ b θ) = 1 := by
    intro θ
    apply d.outer_sphere_cutoff_one hd hb himage ψ hψ1
    have hdist := euclideanTwoToComplex.isometry.dist_eq
      (euclideanTwoToComplex.symm (circleMap z₀ b θ)) (J x)
    simp only [euclideanTwoToComplex.apply_symm_apply] at hdist
    change dist (circleMap z₀ b θ) z₀ =
      dist (euclideanTwoToComplex.symm (circleMap z₀ b θ)) (J x) at hdist
    simpa only [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hbpos.le] using hdist.symm
  have hzero : ∀ y : E₂, y ∉ euclideanTwoToComplex ⁻¹' {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} →
      β.signedInChartAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis x (fun _ => 1) y = 0 := by
    intro y hy
    exact d.coefficient_eq_zero_off_complexAnnulus hd (lt_trans hab hb) himage f ψ β hψ0 hread hsd hsW hy
  have hcoef : ∀ y : E₂, y ∈ euclideanTwoToComplex ⁻¹' {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} →
      β.signedInChartAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis x (fun _ => 1) y =
        extDeriv (fun v => (χ (euclideanTwoToComplex v) •
          (planarAngularForm (G (euclideanTwoToComplex v))).compContinuousLinearMap
            (fderiv ℝ G (euclideanTwoToComplex v))).compContinuousLinearMap
              euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap) y
          ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] := by
    intro y hy
    exact d.coefficient_eq_complexCutoff_on_annulus_offZero hd hb f hfcont hf ψ hφ β hread hy.2
      (by simpa only [G, J, euclideanTwoToComplex.symm_apply_apply] using hG0 (euclideanTwoToComplex y) hy)
  dsimp only
  exact d.chartIntegral_eq_circle_winding hd l β hsd G z₀ ha.le hab hG hG0 χ hχ hχ0 hχ1 hzero hcoef

#print axioms InteriorCoordinateDisk.chartIntegral_eq_actual_local_winding_offZero
end PLaplaceGenus
