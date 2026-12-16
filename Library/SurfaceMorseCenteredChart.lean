import SurfaceMorseChartIndex

noncomputable section

set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

open Function Filter Set TauCeti Metric
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "c" => euclideanTwoToComplex

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

private def centeredChartPoint (x : M) (z : ℂ) : E :=
  euclideanTwoToComplex.symm (z + c ((extChartAt HS x) x))

omit [IsManifold HS ∞ M] in
private theorem centeredChartPoint_zero (x : M) :
    centeredChartPoint x 0 = extChartAt HS x x := by simp [centeredChartPoint]

omit [IsManifold HS ∞ M] in
private theorem norm_centeredChartPoint_sub (x : M) (z : ℂ) :
    ‖centeredChartPoint x z - extChartAt HS x x‖ = ‖z‖ := by
  simp [centeredChartPoint]

omit [IsManifold HS ∞ M] in
private theorem centeredChartPoint_contDiff (x : M) :
    ContDiff ℝ ∞ (centeredChartPoint x) :=
  euclideanTwoToComplex.symm.toContinuousLinearEquiv.contDiff.comp (contDiff_id.add contDiff_const)

omit [IsManifold HS ∞ M] in
private theorem centeredChartPoint_hasFDerivAt (x : M) (z : ℂ) :
    HasFDerivAt (centeredChartPoint x) euclideanTwoToComplex.symm.toContinuousLinearEquiv.toContinuousLinearMap z :=
  euclideanTwoToComplex.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
    ((hasFDerivAt_id z).add_const _)

def centeredPreferredChartInverse (x : M) : ℂ → M :=
  (extChartAt HS x).symm ∘ centeredChartPoint x

omit [IsManifold HS ∞ M] in
theorem centeredPreferredChartInverse_zero (x : M) : centeredPreferredChartInverse x 0 = x := by
  rw [centeredPreferredChartInverse, Function.comp_apply, centeredChartPoint_zero]
  exact (extChartAt HS x).left_inv (mem_extChartAt_source x)

theorem centeredPreferredChartInverse_smooth_invertible
    {x : M} (D : InteriorCoordinateDisk x) (hD : D.chart = chartAt H x)
    {z : ℂ} (hz : ‖z‖ < D.radius) :
    ContMDiffAt IC HS ∞ (centeredPreferredChartInverse x) z ∧
      (mfderiv IC HS (centeredPreferredChartInverse x) z).IsInvertible := by
  have hQ := InteriorCoordinateDisk.symm_contMDiffAt_of_norm_lt D hD
    (y := centeredChartPoint x z) ((norm_centeredChartPoint_sub x z).symm ▸ hz)
  have hp := (centeredChartPoint_hasFDerivAt x z).hasMFDerivAt
  refine ⟨hQ.1.comp z (centeredChartPoint_contDiff x).contMDiff.contMDiffAt, ?_⟩
  unfold centeredPreferredChartInverse
  rw [mfderiv_comp z (hQ.1.mdifferentiableAt (by simp)) hp.mdifferentiableAt, hp.mfderiv]
  exact hQ.2.comp ContinuousLinearMap.isInvertible_equiv

theorem mfderiv_centeredPreferredChartInverse_zero
    {x : M} (D : InteriorCoordinateDisk x) (hD : D.chart = chartAt H x) :
    (mfderiv IC HS (centeredPreferredChartInverse x) 0 : ℂ →L[ℝ] E) =
      euclideanTwoToComplex.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  let J := extChartAt HS x
  have ht : ball (J x) D.radius ⊆ J.target := by
    simpa only [J, extChartAt, hD] using ball_subset_closedBall.trans D.ball_target
  have hn : range HS ∈ 𝓝 (J x) :=
    mem_of_superset (ball_mem_nhds _ D.radius_pos) (ht.trans (extChartAt_target_subset_range x))
  have hder : (mfderiv (𝓡 2) HS J.symm (J x) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
    rw [← mfderivWithin_of_mem_nhds hn]
    exact mfderivWithin_range_extChartAt_symm
  have hQ := InteriorCoordinateDisk.symm_contMDiffAt_of_norm_lt D hD
    (y := J x) (by change ‖J x - J x‖ < D.radius; simpa only [sub_self, norm_zero] using D.radius_pos)
  have hp := (centeredChartPoint_hasFDerivAt x 0).hasMFDerivAt
  have hQ' : MDifferentiableAt (𝓡 2) HS J.symm (centeredChartPoint x 0) := by
    rw [centeredChartPoint_zero]
    exact hQ.1.mdifferentiableAt (by simp)
  unfold centeredPreferredChartInverse
  rw [mfderiv_comp 0 hQ' hp.mdifferentiableAt, hp.mfderiv]
  let T (q : E) : E →L[ℝ] E := mfderiv (𝓡 2) HS J.symm q
  have hD0 : T (centeredChartPoint x 0) = ContinuousLinearMap.id ℝ E :=
    (congrArg T (centeredChartPoint_zero x)).trans hder
  change (T (centeredChartPoint x 0)).comp _ = _
  rw [hD0, ContinuousLinearMap.id_comp]

theorem Data.morseIndex_centeredPreferredChartInverse
    (d : Data M) (g : C^∞⟮𝓡 2, d.Space; 𝓘(ℝ), ℝ⟯) (hg : IsMorse (𝓡 2) g)
    {x : M} (hx : x ∈ criticalPoints HS (g ∘ d.inclusion))
    (D : InteriorCoordinateDisk x) (hD : D.chart = chartAt H x) :
    let u := (g ∘ d.inclusion) ∘ centeredPreferredChartInverse x
    ContDiffAt ℝ 2 u 0 ∧ IsNondegenerateCriticalPoint u 0 ∧
      manifoldMorseIndex (𝓡 2) g (d.inclusion x) = morseIndex u 0 := by
  obtain ⟨hf,hc,hindex⟩ := d.morseIndex_inclusion_chartSymm g hg hx D hD
  let φ := centeredChartPoint x
  let f := g ∘ d.inclusion ∘ (extChartAt HS x).symm
  have hφ0 : φ 0 = extChartAt HS x x := centeredChartPoint_zero x
  have hf' : ContDiffAt ℝ 2 f (φ 0) := hφ0.symm ▸ hf
  have hc' : IsNondegenerateCriticalPoint f (φ 0) := hφ0.symm ▸ hc
  have hφ : ContDiffAt ℝ 2 φ 0 := (centeredChartPoint_contDiff x).contDiffAt.of_le (by simp)
  have hφI : (fderiv ℝ φ 0).IsInvertible := by
    rw [(centeredChartPoint_hasFDerivAt x 0).fderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  have hIdx := morseIndex_comp hf' hφ hc'.fderiv_eq_zero hφI
  rw [hφ0] at hIdx
  exact ⟨hf'.comp 0 hφ, (isNondegenerateCriticalPoint_comp_iff hf' hφ hφI).mpr hc',
    hindex.trans hIdx.symm⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.centeredPreferredChartInverse_smooth_invertible
#print axioms PLaplaceGenus.SurfaceExtension.mfderiv_centeredPreferredChartInverse_zero

#print axioms PLaplaceGenus.SurfaceExtension.Data.morseIndex_centeredPreferredChartInverse
