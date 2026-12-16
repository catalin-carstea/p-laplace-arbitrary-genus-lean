import SurfaceInverseUniquenessInterface
import SurfaceDensityWeakUniqueness

/-!
# Theorem A.1, step B1: weak Dirichlet-to-Neumann maps determine boundary currents

Equality of the weak linear Dirichlet-to-Neumann maps of two positive continuous
conductivity densities identifies the normal current densities `(Cₖ ∇uₖ)₀` of any
two weak solutions with the same trace, on every inner boundary window where
their gradients have representatives continuous up to the closed chart core.
This is the measurement hypothesis of Henkin–Santacesaria, Corollary 1.2, as
used in the proof of Theorem A.1 (`th:HS`).
-/

open Set MeasureTheory TopologicalSpace Matrix TauCeti
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem b1_two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private theorem b1_one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num

/-- With the determinant weight, the quadratic metric flux of the realizing
metric is the density applied to the covector. -/
theorem sqrt_det_smul_fluxVector_two_linearDensityMetric {G C : Mat₂} (hG : G.PosDef)
    (hC : C.PosDef) (v : Covector) :
    Real.sqrt C.det • fluxVector 2 (linearDensityMetric G C) v = C *ᵥ v := by
  funext k
  have h := weighted_fluxPair_two_linearDensityMetric hG hC v (Pi.single k 1)
  rw [← dotProduct_fluxVector] at h
  simpa [dotProduct, Pi.single_apply] using h

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a b1_two_ne_top
local notation "X" => BoundaryTraceSpace (p := 2) c hc
local notation "T" => surfaceBoundaryTraceL c hc horient (p := (2 : ℝ≥0∞)) b1_one_lt_two b1_two_ne_top

omit [Fintype ι] in
include hc in
/-- The continuous determinant weight of a density agrees with `√det C` up to
the closed chart core, by continuity from the open chart domain. -/
theorem surfaceDensityWeight_eq_on_coordinateClosure (C : SurfaceConductivityDensity c)
    {σ : M → ℝ} (hσ : Continuous σ)
    (hσcoord : ∀ i q, q ∈ (c i).domain → σ ((c i).coordinates.symm q) = Real.sqrt (C.coeff i q).det)
    (i : ι) {q : ChartPlane} (hq : q ∈ (c i).coordinateClosure) :
    σ ((c i).coordinates.symm q) = Real.sqrt (C.coeff i q).det := by
  have h₁ : ContinuousOn (fun q => σ ((c i).coordinates.symm q)) (c i).coordinateClosure :=
    hσ.comp_continuousOn (c i).continuousOn_coordinateClosure_inverse
  have h₂ : ContinuousOn (fun q => Real.sqrt (C.coeff i q).det) (c i).coordinateClosure :=
    Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn (C.continuousOn i))
  exact Set.EqOn.of_subset_closure (fun q hq => hσcoord i q hq) h₁ h₂
    ((c i).domain_subset_coordinateClosure (hc i))
    ((c i).coordinateClosure_eq_closure_domain (hc i)).le hq

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The quadratic density flux on compatible sections does not depend on the
subordinate partition of unity. -/
theorem surfaceDensityFlux_partition_independent
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (θ ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hθ : θ.IsSubordinate (fun i => (c i).source))
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (v w : V) :
    surfaceDensityFlux hc horient C θ v.1 w.1 = surfaceDensityFlux hc horient C ρ v.1 w.1 := by
  obtain ⟨σ, hσ, hσpos, hσcoord⟩ := exists_surfaceDensityWeight hc horient C θ hθ
  have hpart :=
    surface_metricFlux_partition_independent_of_continuous c hc horient b1_one_lt_two b1_two_ne_top
      (C.realizingMetric hc horient g) σ hσ (fun x => (hσpos x).le) θ ρ hθ hρ v w
  exact (surfaceDensityFlux_eq_quadraticMetricFlux hc horient C g hσcoord θ v.1 w.1).symm.trans
    (hpart.trans (surfaceDensityFlux_eq_quadraticMetricFlux hc horient C g hσcoord ρ v.1 w.1))

section Preconnected

variable [CompactSpace M] [PreconnectedSpace M]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- A weak solution is the canonical harmonic lift of its own trace, so the
common response `Λ` evaluates its flux against every test section. -/
theorem weakDN_response_eq_flux (g : SurfaceMetricInCharts c)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (C : SurfaceConductivityDensity c)
    (ρ θ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (hθ : θ.IsSubordinate (fun i => (c i).source))
    (H : X →L[ℝ] V) (Λ : X →L[ℝ] X →L[ℝ] ℝ) (hH : ∀ f, T (H f) = f)
    (hΛ : ∀ f (w : V), Λ f (T w) = surfaceDensityFlux hc horient C ρ (H f).val w.val)
    (u : V) (hw : ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C θ u.val w.val = 0) :
    ∀ w : V, Λ (T u) (T w) = surfaceDensityFlux hc horient C θ u.val w.val := by
  obtain ⟨σ, hσ, hσpos, hσco⟩ := exists_surfaceDensityWeight hc horient C ρ hρ
  obtain ⟨B, hB⟩ := exists_surfaceDensityBilinear hc horient C g hσ hσpos hσco ρ hρ
  have hd : u - H (T u) = 0 := by
    apply DirichletHolder.surfaceDensityWeak_eq_zero_of_trace_zero c hc horient C g hcover
      root hroot ρ hρ
    · rw [map_sub, hH, sub_self]
    · intro w hw0
      rw [← hB, Submodule.coe_sub, map_sub, sub_apply, hB, hB, ← hΛ, hw0,
        map_zero, surfaceDensityFlux_partition_independent hc horient C g ρ θ hρ hθ u w,
        hw w hw0, sub_zero]
  have hu : u = H (T u) := sub_eq_zero.mp hd
  intro w
  rw [hΛ, ← hu]
  exact surfaceDensityFlux_partition_independent hc horient C g ρ θ hρ hθ u w

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Step B1.** Equal weak linear Dirichlet-to-Neumann maps give equal
boundary currents. -/
theorem sameBoundaryCurrents_of_weakDN (g : SurfaceMetricInCharts c)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (C₁ C₂ : SurfaceConductivityDensity c) (hDN : SameWeakLinearDN hc horient C₁ C₂) :
    SameBoundaryCurrents hc horient C₁ C₂ := by
  obtain ⟨ρ, hρ, H₁, H₂, Λ, hH₁, hH₂, hΛ₁, hΛ₂⟩ := hDN
  intro θ hθ u₁ u₂ hT hw₁ hw₂ j v₁ v₂ hv₁ hv₂ hvc₁ hvc₂ y hy
  have hR₁ := weakDN_response_eq_flux hc horient g hcover root hroot C₁ ρ θ hρ hθ H₁ Λ hH₁ hΛ₁ u₁ hw₁
  have hR₂ := weakDN_response_eq_flux hc horient g hcover root hroot C₂ ρ θ hρ hθ H₂ Λ hH₂ hΛ₂ u₂ hw₂
  rw [hT] at hR₁
  obtain ⟨σ₁, hσ₁, hσ₁pos, hσ₁co⟩ := exists_surfaceDensityWeight hc horient C₁ θ hθ
  obtain ⟨σ₂, hσ₂, hσ₂pos, hσ₂co⟩ := exists_surfaceDensityWeight hc horient C₂ θ hθ
  have hJ := surfaceBoundaryCurrent_eq_normalComponent_on_innerWindow hc horient
    b1_one_lt_two b1_two_ne_top
    (C₁.realizingMetric hc horient g) (C₂.realizingMetric hc horient g) σ₁ σ₂ hσ₁ hσ₂
    (fun x => (hσ₁pos x).le) (fun x => (hσ₂pos x).le) θ θ hθ hθ u₁ u₂ (Λ (T u₂))
    (fun w => (hR₁ w).trans
      (surfaceDensityFlux_eq_quadraticMetricFlux hc horient C₁ g hσ₁co θ u₁.val w.val).symm)
    (fun w => (hR₂ w).trans
      (surfaceDensityFlux_eq_quadraticMetricFlux hc horient C₂ g hσ₂co θ u₂.val w.val).symm)
    j v₁ v₂ hv₁ hv₂ hvc₁ hvc₂ y hy
  have hq := boundaryModelPoint_mem_coordinateClosure (c j) hy
  have key (C : SurfaceConductivityDensity c) {σ : M → ℝ} (hσ : Continuous σ)
      (hσco : ∀ i q, q ∈ (c i).domain → σ ((c i).coordinates.symm q) = Real.sqrt (C.coeff i q).det)
      (v : ChartPlane → Covector) :
      (surfaceChartFluxVector (2 : ℝ≥0∞).toReal (C.realizingMetric hc horient g) σ j v (0, y)).1 =
        (C.coeff j (chartProductCoordinates.symm (0, y)) *ᵥ
          v (chartProductCoordinates.symm (0, y))) 0 := by
    have hw := surfaceDensityWeight_eq_on_coordinateClosure hc C hσ hσco j hq
    have hv := sqrt_det_smul_fluxVector_two_linearDensityMetric (g.posDef j _ hq) (C.posDef j _ hq)
      (v (chartProductCoordinates.symm (0, y)))
    have hv0 := congrFun hv 0
    simp only [Pi.smul_apply, smul_eq_mul] at hv0
    simp only [surfaceChartFluxVector, ENNReal.toReal_ofNat]
    rw [hw]
    exact hv0
  rw [key C₁ hσ₁ hσ₁co, key C₂ hσ₂ hσ₂co] at hJ
  exact neg_inj.mp hJ

end Preconnected

/-- The inverse direction of Theorem A.1 from a reference metric in charts
and the Henkin–Santacesaria core premise. Step B1 is discharged. -/
theorem theorem_A1_inverse_of_metric [CompactSpace M] [ConnectedSpace M] (g : SurfaceMetricInCharts c)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (core : HenkinSantacesariaCorePremise hc horient)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ :=
  theorem_A1_inverse_of_core hc horient
    (fun C₁ C₂ h => sameBoundaryCurrents_of_weakDN hc horient g hcover root hroot C₁ C₂ h)
    core hcover hbd C₁ C₂ h₁ h₂ hDN

end PLaplaceGenus

#print axioms PLaplaceGenus.sqrt_det_smul_fluxVector_two_linearDensityMetric
#print axioms PLaplaceGenus.surfaceDensityWeight_eq_on_coordinateClosure
#print axioms PLaplaceGenus.surfaceDensityFlux_partition_independent
#print axioms PLaplaceGenus.weakDN_response_eq_flux
#print axioms PLaplaceGenus.sameBoundaryCurrents_of_weakDN
#print axioms PLaplaceGenus.theorem_A1_inverse_of_metric
