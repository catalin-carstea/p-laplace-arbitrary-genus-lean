import SurfaceAngularIndexReadout
import EuclideanCircleCutoff
noncomputable section
set_option maxHeartbeats 4000000
open Set MeasureTheory TauCeti Complex Filter
open scoped Manifold ContDiff Real Topology
namespace PLaplaceGenus
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem InteriorCoordinateDisk.chartIntegral_eq_circle_winding
    {x : M} (d : InteriorCoordinateDisk x) (hd : d.chart = chartAt (EuclideanHalfSpace 2) x)
    (l : Manifold.OrientationLift (𝓡∂ 2) M (Fin 2))
    (β : RoughForm (𝓡∂ 2) M ℝ 2)
    (hβ : _root_.tsupport (α := E₂ [⋀^Fin 2]→L[ℝ] ℝ) β ⊆ d.openDisk)
    (G : ℂ → ℂ) (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hG : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 2 G z)
    (hG0 : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, G z ≠ 0)
    (ψ : ℂ → ℝ)
    (hψ : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 1 ψ z)
    (hψ0 : ∀ θ, ψ (circleMap z₀ a θ) = 0)
    (hψ1 : ∀ θ, ψ (circleMap z₀ b θ) = 1)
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
  obtain ⟨F, z, γ, hF, hγ, hi⟩ := euclideanTwo_circleCutoff_integral_eq_normalized_index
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


/-- A vanished surface form has a vanished chart coefficient. -/
theorem unsigned_chartCoefficient_eq_zero_of_value_eq_zero
    (β : RoughForm (𝓡∂ 2) M ℝ 2) (x : M) (y : E₂)
    (hβ : β ((extChartAt (𝓡∂ 2) x).symm y) = 0) :
    β.signedInChartAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis x (fun _ => 1) y = 0 := by
  classical
  rw [RoughForm.signedInChartAt_apply]
  split_ifs with hy
  · simp only [Units.val_one, Int.cast_one, one_mul]
    rw [RoughForm.inChartAt_apply, hβ]
    rfl
  · rfl

/-- A cutoff which vanishes locally contributes no exterior derivative there. -/
theorem surfaceAngular_cutoff_mextDeriv_eq_zero
    (f : M → ℂ) (ψ : M → ℝ) (x : M) (hψ : ∀ᶠ z in 𝓝 x, ψ z = 0) :
    mextDeriv (fun z => ψ z • surfaceAngularForm f z) x = 0 := by
  have he : ∀ᶠ z in 𝓝 x, (ψ z • surfaceAngularForm f z) =
      (0 : RoughForm (𝓡∂ 2) M ℝ 1) z := by
    filter_upwards [hψ] with z hz
    simp [hz]
  have h := mextDeriv_congr_of_eventuallyEq he
  rw [mextDeriv_zero] at h
  exact h

-- Separate the part of the cutoff support belonging to each disk.
omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] in
theorem disjoint_closedDisks_inter_cover_subset
    {ι : Type*} {C U : ι → Set M} {K : Set M}
    (hUC : ∀ i, U i ⊆ C i) (hdis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hK : K ⊆ ⋃ i, U i) (i : ι) : K ∩ C i ⊆ U i := by
  classical
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hK hx.1)
  by_cases h : i = j
  · simpa [h] using hj
  · exact False.elim ((Set.disjoint_left.mp (hdis h)) hx.2 (hUC j hj))

#print axioms disjoint_closedDisks_inter_cover_subset
#print axioms surfaceAngular_cutoff_mextDeriv_eq_zero
#print axioms unsigned_chartCoefficient_eq_zero_of_value_eq_zero
#print axioms InteriorCoordinateDisk.chartIntegral_eq_circle_winding
end PLaplaceGenus
