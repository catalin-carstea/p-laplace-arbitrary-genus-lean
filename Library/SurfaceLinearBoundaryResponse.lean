import SurfaceDensityBilinear
import SurfaceFluxPartition
import BoundedHarmonicLift

open Set TopologicalSpace
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

private theorem unique_harmonic_of_unique_solution_current
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : V →L[ℝ] X) (R : X →L[ℝ] V) (hR : Function.RightInverse R T)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (F : V → V → ℝ) (hF : ∀ u w, F u w = B u w)
    (f : X)
    (hsol : ∃! u : V, T u = f ∧ (∀ w : V, T w = 0 → F u w = 0) ∧
      ∃! Λ : X →L[ℝ] ℝ, ∀ w : V, Λ (T w) = F u w) :
    ∃! u : V, T u = f ∧ ∀ w : T.ker, B u w = 0 := by
  obtain ⟨u, ⟨hu, hweak, _⟩, huniq⟩ := hsol
  refine ⟨u, ⟨hu, fun w => (hF u w).symm.trans (hweak w w.property)⟩, ?_⟩
  rintro v ⟨hv, hvweak⟩
  refine huniq v ⟨hv, fun w hw => (hF v w).trans (hvweak ⟨w, hw⟩), ?_⟩
  refine ⟨(B v).comp R, ?_, ?_⟩
  · intro w
    have hz : w - R (T w) ∈ T.ker := by
      change T (w - R (T w)) = 0
      rw [map_sub, hR, sub_self]
    have h := hvweak ⟨_, hz⟩
    change B v (w - R (T w)) = 0 at h
    rw [map_sub, sub_eq_zero] at h
    exact h.symm.trans (hF v w).symm
  · intro L hL
    apply ContinuousLinearMap.ext
    intro k
    have h := hL (R k)
    rw [hR, hF] at h
    exact h

private theorem symmetric_response_of_symmetric_flux
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : V →L[ℝ] X) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (F : V → V → ℝ) (hF : ∀ u w, B u w = F u w)
    (hSymm : ∀ u w, F u w = F w u)
    (hsol : ∀ f : X, ∃! u : V, T u = f ∧ ∀ w : T.ker, B u w = 0) :
    ∃ (H : X →L[ℝ] V) (Λ : X →L[ℝ] X →L[ℝ] ℝ),
      (∀ f, T (H f) = f) ∧
      (∀ f w, Λ f (T w) = F (H f) w) ∧
      (∀ f k, Λ f k = Λ k f) ∧
      (∀ f (u : V), T u = f → (∀ w : V, T w = 0 → F u w = 0) → u = H f) := by
  obtain ⟨H, Λ, hH, hΛ⟩ := exists_bounded_harmonic_boundary_response T B hsol
  refine ⟨H, Λ, fun f => (hH f).1, fun f w => (hΛ f w).trans (hF (H f) w), ?_, ?_⟩
  · intro f k
    calc
      Λ f k = B (H f) (H k) := (congrArg (Λ f) (hH k).1.symm).trans (hΛ f (H k))
      _ = B (H k) (H f) := (hF _ _).trans ((hSymm _ _).trans (hF _ _).symm)
      _ = Λ k f := (hΛ k (H f)).symm.trans (congrArg (Λ k) (hH f).1)
  · intro f u hu hw
    obtain ⟨v, _, huniq⟩ := hsol f
    have hus := huniq u ⟨hu, fun w => (hF u w).trans (hw w w.property)⟩
    exact hus.trans (huniq (H f) (hH f)).symm


set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
omit [CompactSpace M] [PreconnectedSpace M] in
private theorem density_flux_partition_independent
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    {σ : M → ℝ} (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (hσcoord : ∀ i q, q ∈ (c i).domain → σ ((c i).coordinates.symm q) = Real.sqrt (C.coeff i q).det)
    (θ ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hθ : θ.IsSubordinate (fun i => (c i).source))
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (v w : (toSobolevChartFamily c hc horient).compatibleSubmodule (p := 2) (by simp)) :
    surfaceDensityFlux hc horient C θ v.1 w.1 = surfaceDensityFlux hc horient C ρ v.1 w.1 := by
  have hp : (1 : ℝ≥0∞) < 2 := by norm_num
  have hpTop : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hpart :=
    surface_metricFlux_partition_independent_of_continuous c hc horient hp hpTop
      (C.realizingMetric hc horient g) σ hσ (fun x => (hσpos x).le) θ ρ hθ hρ v w
  exact (surfaceDensityFlux_eq_quadraticMetricFlux hc horient C g hσcoord θ v.1 w.1).symm.trans
    (hpart.trans (surfaceDensityFlux_eq_quadraticMetricFlux hc horient C g hσcoord ρ v.1 w.1))

set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem existsUnique_harmonic_surfaceDensity
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {σ : M → ℝ} (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (hσcoord : ∀ i q, q ∈ (c i).domain → σ ((c i).coordinates.symm q) = Real.sqrt (C.coeff i q).det) :
    let a := toSobolevChartFamily c hc horient
    let V := a.compatibleSubmodule (p := 2) (by simp)
    let X := BoundaryTraceSpace (p := 2) c hc
    let T := surfaceBoundaryTraceL c hc horient (p := 2) (by norm_num) (by simp)
    ∀ (Bv : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ (v w : V), Bv v w = surfaceDensityFlux hc horient C ρ v.1 w.1) →
      ∀ f : X, ∃! u : V, T u = f ∧ ∀ w : T.ker, Bv u w = 0 := by
  intro a V X T Bv hB f
  have hp : (1 : ℝ≥0∞) < 2 := by norm_num
  have hpTop : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  obtain ⟨R, hR⟩ := exists_surfaceBoundaryTrace_rightInverseL c hc horient hp hpTop hinner
  have hR' : Function.RightInverse (R : X →L[ℝ] V) T := hR
  obtain ⟨θ, hθ, hθsol⟩ :=
    existsUnique_surfaceDensity_solution_current hc horient C g hinner root hroot ρ hρ f
  have hF (v w : V) : surfaceDensityFlux hc horient C θ v.1 w.1 = Bv v w :=
    (density_flux_partition_independent hc horient C g hσ hσpos hσcoord θ ρ hθ hρ v w).trans
      (hB v w).symm
  exact @unique_harmonic_of_unique_solution_current ↥V X V.normedAddCommGroup
    inferInstance inferInstance inferInstance T R hR' Bv
    (fun v w => surfaceDensityFlux hc horient C θ v.1 w.1) hF f hθsol

set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- A positive surface conductivity density determines a bounded linear
harmonic lift and a bounded linear Dirichlet-to-Neumann map in the
fractional quadratic trace space. -/
theorem exists_surfaceDensity_linearBoundaryResponse
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let a := toSobolevChartFamily c hc horient
    let V := a.compatibleSubmodule (p := 2) (by simp)
    let X := BoundaryTraceSpace (p := 2) c hc
    let T := surfaceBoundaryTraceL c hc horient (p := 2) (by norm_num) (by simp)
    ∃ (H : X →L[ℝ] V) (Λ : X →L[ℝ] X →L[ℝ] ℝ),
      (∀ f, T (H f) = f) ∧
      (∀ f (w : V), Λ f (T w) = surfaceDensityFlux hc horient C ρ (H f).1 w.1) ∧
      (∀ f k, Λ f k = Λ k f) ∧
      (∀ f (u : V), T u = f →
        (∀ w : V, T w = 0 → surfaceDensityFlux hc horient C ρ u.1 w.1 = 0) → u = H f) := by
  intro a V X T
  let : CompleteSpace V := a.completeSpace_compatibleSubmodule (p := 2) (by simp)
  obtain ⟨σ, hσ, hσpos, hσcoord⟩ := exists_surfaceDensityWeight hc horient C ρ hρ
  obtain ⟨B, hB⟩ := exists_surfaceDensityBilinear hc horient C g hσ hσpos hσcoord ρ hρ
  let Bv : V →L[ℝ] V →L[ℝ] ℝ := B.bilinearComp V.subtypeL V.subtypeL
  have hBv (v w : V) : Bv v w = surfaceDensityFlux hc horient C ρ v.1 w.1 :=
    hB v.1 w.1
  have hsol := existsUnique_harmonic_surfaceDensity hc horient C g hinner root hroot
    ρ hρ hσ hσpos hσcoord Bv hBv
  exact @symmetric_response_of_symmetric_flux ↥V X V.normedAddCommGroup inferInstance
    inferInstance inferInstance inferInstance inferInstance T Bv
    (fun v w => surfaceDensityFlux hc horient C ρ v.1 w.1)
    (fun v w => hB v.1 w.1) (fun v w => surfaceDensityFlux_symm hc horient C ρ v.1 w.1) hsol

#print axioms exists_surfaceDensity_linearBoundaryResponse

end PLaplaceGenus
