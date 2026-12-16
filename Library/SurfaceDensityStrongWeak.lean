import SurfaceStrongWeakResidual
import SurfaceLinearizedMetric

noncomputable section

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set Matrix TauCeti TopologicalSpace
open scoped NNReal ENNReal Manifold ContDiff BigOperators Matrix Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

local notation "E" => ChartPlane
local notation "a" => toSobolevChartFamily c hc horient

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem one_lt_two_ennreal : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem two_ne_top_ennreal : (2 : ℝ≥0∞) ≠ ⊤ := by simp

local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_ne_top_ennreal
local notation "T" => surfaceBoundaryTraceL c hc horient one_lt_two_ennreal two_ne_top_ennreal

theorem fluxVector_two_realizingDensity {A B : Mat₂}
    (hA : A.PosDef) (hB : B.PosDef) (v : Covector) :
    Real.sqrt B.det • fluxVector 2 (linearDensityMetric A B) v = B *ᵥ v := by
  funext k
  have h := weighted_fluxPair_two_linearDensityMetric hA hB v (Pi.single k 1)
  rw [← dotProduct_fluxVector, single_dotProduct, one_mul, single_dotProduct, one_mul] at h
  exact h

/-- A positive conductivity density with continuous chart divergence
satisfies the inhomogeneous quadratic weak equation. -/
theorem surfaceDensityWeak_forcing_of_coordinateDivergence
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (hcover : (⋃ i, (c i).innerSource) = univ) (u : U) (v : ι → E → Covector)
    (hu : ∀ i, ∀ᵐ q ∂(a).chartMeasure i, WithLp.ofLp (W1p.gradient (u.val i) q) = v i q)
    (hJ : ∀ i, DifferentiableOn ℝ
      (fun x => WithLp.toLp 2 (C.coeff i x *ᵥ v i x)) (c i).domain)
    (R : ι → E → ℝ) (hR : ∀ i, ContinuousOn (R i) (c i).domain)
    (hdiv : ∀ i q, q ∈ (c i).domain →
      coordinateDivergence (fun x => WithLp.toLp 2 (C.coeff i x *ᵥ v i x)) q = R i q)
    (L : U →L[ℝ] ℝ) (hL : ∀ w : U, L w = ∑ i, ∫ x,
      ρ i ((c i).coordinates.symm x) * R i x * W1p.value (w.val i) x ∂(a).chartMeasure i) :
    ∀ w : U, T w = 0 → surfaceDensityFlux hc horient C ρ u.val w.val = -L w := by
  let J (i : ι) (x : E) := WithLp.toLp 2 (C.coeff i x *ᵥ v i x)
  let G := C.realizingMetric hc horient g
  obtain ⟨σ, hσ, hσpos, hσco⟩ := exists_surfaceDensityWeight hc horient C ρ hρ
  let F := weightedSurfaceChartFlux c ((2 : ℝ≥0∞).toReal) G σ v
  have hF (i : ι) : EqOn (F i) (J i) (c i).domain := by
    intro x hx
    have hx' := (c i).domain_subset_coordinateClosure (hc i) hx
    change WithLp.toLp 2 (σ ((c i).coordinates.symm x) • fluxVector ((2 : ℝ≥0∞).toReal)
      (linearDensityMetric (g.coeff i x) (C.coeff i x)) (v i x)) = J i x
    rw [hσco i x hx, ENNReal.toReal_ofNat, fluxVector_two_realizingDensity
      (g.posDef i x hx') (C.posDef i x hx')]
  have hd (i : ι) : DifferentiableOn ℝ (F i) (c i).domain := (hJ i).congr (hF i)
  have hFd i q (hq : q ∈ (c i).domain) : coordinateDivergence (F i) q = R i q := by
    have he : F i =ᶠ[𝓝 q] J i := ((c i).domain.isOpen.eventually_mem hq).mono fun _ hx => hF i hx
    have hl (j : Fin 2) :
        fderiv ℝ (fun y => F i y j) q = fderiv ℝ (fun y => J i y j) q := by
      have h' : (fun y => F i y j) =ᶠ[𝓝 q] fun y => J i y j :=
        he.mono fun _ hy => congrArg (fun z : E => z j) hy
      exact h'.fderiv_eq
    simpa only [coordinateDivergence_eq_sum, hl] using hdiv i q hq
  intro w hw
  have hweak := surfaceWeak_forcing_of_coordinateDivergence c hc horient one_lt_two_ennreal two_ne_top_ennreal
    G σ hσ hσpos ρ hρ hcover u v hu hd R hR hFd L hL w hw
  rw [← surfaceDensityFlux_eq_quadraticMetricFlux hc horient C g hσco ρ u.val w.val]
  exact hweak

/-- Classical zero chart divergence for a positive conductivity density
implies the quadratic weak equation on the surface trace kernel. -/
theorem surfaceDensityWeak_of_coordinateDivergence
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (hcover : (⋃ i, (c i).innerSource) = univ) (u : U) (v : ι → E → Covector)
    (hu : ∀ i, ∀ᵐ q ∂(a).chartMeasure i, WithLp.ofLp (W1p.gradient (u.val i) q) = v i q)
    (hJ : ∀ i, DifferentiableOn ℝ
      (fun x => WithLp.toLp 2 (C.coeff i x *ᵥ v i x)) (c i).domain)
    (hdiv : ∀ i q, q ∈ (c i).domain →
      coordinateDivergence (fun x => WithLp.toLp 2 (C.coeff i x *ᵥ v i x)) q = 0) :
    ∀ w : U, T w = 0 → surfaceDensityFlux hc horient C ρ u.val w.val = 0 := by
  intro w hw
  simpa only [_root_.zero_apply, neg_zero] using
    surfaceDensityWeak_forcing_of_coordinateDivergence c hc horient C g ρ hρ hcover u v hu hJ
      (fun _ _ => 0) (fun _ => continuousOn_const) hdiv 0 (by simp) w hw

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.surfaceDensityWeak_forcing_of_coordinateDivergence
#print axioms PLaplaceGenus.DirichletHolder.surfaceDensityWeak_of_coordinateDivergence
