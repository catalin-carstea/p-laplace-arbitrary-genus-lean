import SurfaceEnergyData
import MetricSupport.MetricFactor

open Filter Matrix MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
noncomputable section

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- A conductivity that is positive definite off its zero set has bounded
weighted factors in the surface charts. Their squared norms represent the
partition-weighted conductivity pairing, including at the zeros. -/
theorem exists_surfaceWeightedConductivityFields
    (C : ι → ChartPlane → Mat₂)
    (hC : ∀ i, ContinuousOn (C i) (c i).coordinateClosure)
    (hpos : ∀ i x, x ∈ (c i).coordinateClosure → (C i x).PosDef ∨ C i x = 0)
    (σ : M → ℝ) (hσ : Continuous σ) (hσnonneg : ∀ x, 0 ≤ σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) :
    ∃ fields : (a).GradientFields,
      ∀ i x, x ∈ (c i).coordinateClosure → ∀ v : ChartPlane,
        ‖fields.field i x v‖ ^ 2 =
          (ρ i ((c i).coordinates.symm x) * σ ((c i).coordinates.symm x)) *
          ((WithLp.ofLp v) ⬝ᵥ C i x *ᵥ (WithLp.ofLp v)) := by
  let w (i : ι) (x : ChartPlane) := ρ i ((c i).coordinates.symm x) * σ ((c i).coordinates.symm x)
  let L (i : ι) (x : ChartPlane) : ChartPlane →L[ℝ] ChartPlane :=
    (Matrix.toEuclideanLin (cholesky₂ (C i x))).toContinuousLinearMap
  let F (i : ι) (x : ChartPlane) : ChartPlane →L[ℝ] ChartPlane := Real.sqrt (w i x) • L i x
  have hw (i : ι) : ContinuousOn (w i) (c i).coordinateClosure :=
    ((ρ i).property.continuous.mul hσ).comp_continuousOn (c i).continuousOn_coordinateClosure_inverse
  have hL (i : ι) : ContinuousOn (L i) (c i).coordinateClosure :=
    cholesky₂_clm_continuousOn.comp (hC i) (fun x hx => hpos i x hx)
  have hF (i : ι) : ContinuousOn (F i) (c i).coordinateClosure :=
    (Real.continuous_sqrt.comp_continuousOn (hw i)).smul (hL i)
  have hbound (i : ι) : ∃ B : ℝ, ∀ x ∈ (c i).coordinateClosure, ‖F i x‖ ≤ B := by
    obtain ⟨B, hB⟩ := (c i).isCompact_coordinateClosure.bddAbove_image (hF i).norm
    exact ⟨B, fun x hx => hB ⟨x, hx, rfl⟩⟩
  choose B hB using hbound
  refine ⟨{ field := F, measurable_field := ?_, upper := fun i => (B i).toNNReal, bound := ?_ }, ?_⟩
  · intro i
    exact ((hF i).mono ((c i).domain_subset_coordinateClosure (hc i))).aestronglyMeasurable
      (c i).domain.isOpen.measurableSet
  · intro i
    filter_upwards [ae_restrict_mem (c i).domain.isOpen.measurableSet] with x hx
    exact (hB i x ((c i).domain_subset_coordinateClosure (hc i) hx)).trans (Real.le_coe_toNNReal _)
  · intro i x hx v
    have hw₀ : 0 ≤ w i x := mul_nonneg (ρ.nonneg i _) (hσnonneg _)
    change ‖(Real.sqrt (w i x) • L i x) v‖ ^ 2 = w i x * _
    rw [smul_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hw₀, show ‖L i x v‖ ^ 2 = _ from norm_cholesky₂_clm_sq (hpos i x hx) v]

end

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceWeightedConductivityFields
