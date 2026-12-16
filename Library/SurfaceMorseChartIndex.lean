import SurfaceMorseCriticalSum
import SurfaceDiskRadii
import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

noncomputable section

set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Metric TauCeti
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

omit [T2Space M] [CompactSpace M] in
theorem InteriorCoordinateDisk.symm_contMDiffAt_of_norm_lt
    {x : M} (D : InteriorCoordinateDisk x) (hD : D.chart = chartAt H x)
    {y : E} (hy : ‖y - extChartAt HS x x‖ < D.radius) :
    ContMDiffAt (𝓡 2) HS ∞ (extChartAt HS x).symm y ∧
      (mfderiv (𝓡 2) HS (extChartAt HS x).symm y).IsInvertible := by
  let J := extChartAt HS x
  have hT : ball (J x) D.radius ⊆ J.target := by
    simpa only [J, extChartAt, hD] using ball_subset_closedBall.trans D.ball_target
  have hy' : y ∈ ball (J x) D.radius := by
    rwa [mem_ball, dist_eq_norm]
  have hny : J.target ∈ 𝓝 y := mem_of_superset (isOpen_ball.mem_nhds hy') hT
  have hR : range HS ∈ 𝓝 y := mem_of_superset hny (extChartAt_target_subset_range x)
  have hInv : (mfderivWithin (𝓡 2) HS J.symm (range HS) y).IsInvertible :=
    isInvertible_mfderivWithin_extChartAt_symm (x := x) (hT hy')
  rw [mfderivWithin_of_mem_nhds hR] at hInv
  exact ⟨(contMDiffOn_extChartAt_symm x).contMDiffAt hny,hInv⟩

omit [T2Space M] [CompactSpace M] in
/-- The original preferred chart inverse is an ambient coordinate
parametrization at an interior point. The chart center is the actual
surface critical point. -/
theorem Data.isLocalDiffeomorphAt_inclusion_chartSymm
    (d : Data M) {x : M} (D : InteriorCoordinateDisk x) (hD : D.chart = chartAt H x) :
    let J := extChartAt HS x
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (d.inclusion ∘ J.symm) (J x) := by
  intro J
  have hT : ball (J x) D.radius ⊆ J.target := by
    simpa only [J, extChartAt, hD] using ball_subset_closedBall.trans D.ball_target
  have hM : ContMDiffOn (𝓡 2) HS ∞ J.symm (ball (J x) D.radius) :=
    (contMDiffOn_extChartAt_symm (I := HS) x).mono hT
  have hsm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (d.inclusion ∘ J.symm) (ball (J x) D.radius) :=
    d.smooth_inclusion.comp_contMDiffOn hM
  have hJ := InteriorCoordinateDisk.symm_contMDiffAt_of_norm_lt D hD
    (y := J x) (by change ‖J x - J x‖ < D.radius; simpa only [sub_self, norm_zero] using D.radius_pos)
  apply isLocalDiffeomorphAt_of_injective_mfderiv hsm isOpen_ball
    (mem_ball_self D.radius_pos) BoundarylessManifold.isInteriorPoint (by simp)
  · rw [mfderiv_comp (J x) (d.smooth_inclusion.mdifferentiableAt (by simp))
      (hJ.1.mdifferentiableAt (by simp))]
    exact (d.inclusion_mfderiv_injective _).comp hJ.2.injective
  · rfl

omit [T2Space M] [CompactSpace M] in
/-- Read the ambient Morse index of the restricted defining function
in the actual preferred interior chart of the bordered surface. -/
theorem Data.morseIndex_inclusion_chartSymm
    (d : Data M) (g : C^∞⟮𝓡 2, d.Space; 𝓘(ℝ), ℝ⟯) (hg : IsMorse (𝓡 2) g)
    {x : M} (hx : x ∈ criticalPoints HS (g ∘ d.inclusion))
    (D : InteriorCoordinateDisk x) (hD : D.chart = chartAt H x) :
    let J := extChartAt HS x
    let u := g ∘ d.inclusion ∘ J.symm
    ContDiffAt ℝ 2 u (J x) ∧ IsNondegenerateCriticalPoint u (J x) ∧
      manifoldMorseIndex (𝓡 2) g (d.inclusion x) = morseIndex u (J x) := by
  intro J u
  have hloc := d.isLocalDiffeomorphAt_inclusion_chartSymm D hD
  have hsm := hloc.contMDiffAt
  obtain ⟨Ψ,hΨ,hΨeq⟩ := hloc
  let e := Ψ.symm.toOpenPartialHomeomorph
  have he : e ∈ IsManifold.maximalAtlas (𝓡 2) 2 d.Space :=
    e.mem_maximalAtlas_of_contMDiffOn (Ψ.symm.contMDiffOn.of_le (by simp))
      (Ψ.contMDiffOn.of_le (by simp))
  have hJx : J.symm (J x) = x := J.left_inv (mem_extChartAt_source x)
  have hΨx : Ψ (J x) = d.inclusion x := by
    rw [← hΨeq hΨ]
    exact congrArg d.inclusion hJx
  have hex : d.inclusion x ∈ e.source := hΨx ▸ Ψ.map_source hΨ
  have hE : (e.extend (𝓡 2)) (d.inclusion x) = J x := by
    change Ψ.symm (d.inclusion x) = J x
    rw [← hΨx]
    exact Ψ.left_inv hΨ
  have hEq : (g ∘ (e.extend (𝓡 2)).symm) =ᶠ[𝓝 (J x)] u := by
    filter_upwards [Ψ.open_source.mem_nhds hΨ] with y hy
    exact congrArg g (hΨeq hy).symm
  have hc : d.inclusion x ∈ criticalPoints (𝓡 2) g := (d.mem_criticalPoints_pullback_iff g x).mp hx
  have hN := hg.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hc
  have hN' := (isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he hex).mp hN
  have hI := manifoldMorseIndex_eq_morseIndex_of_mem_maximalAtlas he hex
    ((g.contMDiff.of_le (by simp)).contMDiffAt) hc
  rw [hE] at hN' hI
  exact ⟨((g.contMDiff.contMDiffAt.comp (J x) hsm).of_le (by simp)).contDiffAt,
    hN'.congr_of_eventuallyEq hEq, hI.trans (morseIndex_congr_of_eventuallyEq hEq)⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.morseIndex_inclusion_chartSymm
