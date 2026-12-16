import SurfaceFlatGlobalCaller
import SurfaceFlatCutoffTrace
import SurfaceCoordinateClosure

noncomputable section
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function MeasureTheory TopologicalSpace Matrix TauCeti TauCeti.PDE
open scoped NNReal ENNReal Manifold ContDiff BigOperators Distributions Gradient InnerProductSpace
namespace PLaplaceGenus.DirichletHolder
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem oneLT : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp
local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) a twoFinite
local notation "T" => surfaceBoundaryTraceL c hc horient oneLT twoFinite
local notation "E" => ChartPlane

/-- At an inner-chart physical boundary point, zero surface trace and C¹ chart
coefficients give the first H² gain near that point. -/
theorem surfaceDensityPoisson_chart_flatBoundary_globalWitness_of_zeroTrace_with_readings
    (reference : SurfaceMetricInCharts c) (C : SurfaceConductivityDensity c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (F : SurfaceHolder c α) (u : U)
    (hu : ∀ w : (T).ker,
      surfaceDensityFlux hc horient C ρ u.val (w : U).val =
        -(∑ i, ∫ x, chartReferenceForcing reference ρ F i x *
          W1p.value ((w : U).val i) x ∂(a).chartMeasure i))
    (htrace : T u = 0)
    (j : ι) (x : M) (hx : x ∈ (c j).innerSource)
    (_hxB : x ∈ (𝓡∂ 2).boundary M)
    (hC : ∀ k l, ContDiffOn ℝ 1 (fun q => C.coeff j q k l)
      (c j).coordinateClosure) :
    ∃ H : Opens E, (∀ z, z ∈ H ↔ 0 < z 0) ∧
    ∃ V : Opens E, ((c j).chart x).val ∈ V ∧ (c j).domain ⊓ V = H ⊓ V ∧
    ∃ (lam Lam : ℝ) (a' : E → Matrix (Fin 2) (Fin 2) ℝ) (K' : ℝ≥0)
      (w : W1p0 volume H 2) (g : Lp ℝ 2 ((volume : Measure E).restrict (H : Set E))),
      UniformlyEllipticOn H a' lam Lam ∧
      LipschitzWith K' (fun x => matrixBilinearForm (a' x)) ∧
      IsWeakSolutionDirichlet a' 0 0 g w ∧
      (∀ᵐ y ∂volume.restrict ((c j).domain ⊓ V), W1p.value w.val y = W1p.value (u.val j) y) ∧
      (∀ᵐ y ∂volume.restrict ((c j).domain ⊓ V), W1p.gradient w.val y = W1p.gradient (u.val j) y) ∧
      EqOn a' (C.coeff j) ((c j).domain ⊓ V : Opens E) ∧
      (∀ᵐ y ∂volume.restrict ((c j).domain ⊓ V),
        g y = -(Real.sqrt (reference.coeff j y).det * domainRead (c j).coordinateClosure (F.val j) y)) := by
  let q : E := ((c j).chart x).val
  have hq : q ∈ ball (c j).center.val ((c j).radius / 2) := (c j).mem_innerSource_iff.mp hx |>.2
  obtain ⟨r, hr, hrball⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hq)
  let W : Opens E := ⟨ball q r, isOpen_ball⟩
  let V : Opens E := ⟨ball q (r / 2), isOpen_ball⟩
  have hW : (W : Set E) ⊆ ball (c j).center.val ((c j).radius / 2) :=
    (ball_subset_closedBall : ball q r ⊆ closedBall q r).trans hrball
  have hV : IsCompact (closure (V : Set E)) :=
    (isCompact_closedBall q (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hVW : closure (V : Set E) ⊆ W :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  let H : Opens E := ⟨{z | 0 < z 0}, isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)⟩
  have hgeom : ((c j).domain : Set E) ∩ W = (H : Set E) ∩ W := by
    ext z
    change (z ∈ ball (c j).center.val (c j).radius ∧ 0 < z 0) ∧ z ∈ W ↔
      (0 < z 0) ∧ z ∈ W
    constructor
    · rintro ⟨⟨_, hz⟩, hw⟩; exact ⟨hz, hw⟩
    · rintro ⟨hz, hw⟩
      refine ⟨⟨?_, hz⟩, hw⟩
      exact ball_subset_ball (by linarith [(c j).radius_pos]) (hW hw)
  have hconv : Convex ℝ (c j).coordinateClosure := by
    rw [(c j).coordinateClosure_eq_closure_domain (hc j)]
    exact (c j).convex_domain.closure
  choose K hK using fun k l => (hC k l).exists_lipschitzOnWith (by simp) hconv
    (c j).isCompact_coordinateClosure
  have hK' : LipschitzOnWith (∑ k, ∑ l, K k l)
      (fun z => matrixBilinearForm (C.coeff j z))
      (((c j).domain : Set E) ∩ W) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    have hy' := (c j).domain_subset_coordinateClosure (hc j) hy.1
    have hz' := (c j).domain_subset_coordinateClosure (hc j) hz.1
    rw [dist_eq_norm, ← matrixBilinearForm_sub]
    refine (norm_matrixBilinearForm_le_sum_abs _).trans ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [Matrix.sub_apply, ← Real.dist_eq]
    exact (hK k l).dist_le_mul y hy' z hz'
  have htracej : ∀ᵐ y ∂((volume : Measure ℝ).restrict (c j).innerBoundaryWindow),
      ((c j).chartFractionalTraceL oneLT twoFinite (u.val j)).1.1 y = 0 := by
    have h := coe_surfaceBoundaryTraceL_ae c hc horient oneLT twoFinite u j
    rw [htrace, map_zero] at h
    exact h.symm.trans (Lp.coeFn_zero ℝ 2 _)
  have hcut : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
      ∃ v : W1p0 volume (c j).domain 2,
        W1p.value v.val =ᵐ[volume.restrict (c j).domain] fun y => ψ y * W1p.value (u.val j) y := by
    intro ψ hψ hψc hψs
    exact (c j).chart_zeroTrace_cutoff_mem_w1p0 (u.val j) htracej ψ hψ hψc (hψs.trans hW)
  have hVW' : (V : Set E) ⊆ W := subset_closure.trans hVW
  have hgeomV : (c j).domain ⊓ V = H ⊓ V := by
    apply SetLike.coe_injective
    change ((c j).domain : Set E) ∩ V = (H : Set E) ∩ V
    calc
      _ = (((c j).domain : Set E) ∩ W) ∩ V := by rw [inter_assoc, inter_eq_right.mpr hVW']
      _ = _ := by rw [hgeom, inter_assoc, inter_eq_right.mpr hVW']
  refine ⟨H, (fun _ => Iff.rfl), V, mem_ball_self (by linarith), hgeomV, ?_⟩
  exact surfaceDensityPoisson_chart_flatBoundary_globalWitness_with_readings hc horient reference C
    hcover ρ hρ F u hu j H W V (∑ k, ∑ l, K k l) hgeom hK' hcut hV hVW

theorem surfaceDensityPoisson_chart_flatBoundary_globalWitness_of_zeroTrace
    (reference : SurfaceMetricInCharts c) (C : SurfaceConductivityDensity c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (F : SurfaceHolder c α) (u : U)
    (hu : ∀ w : (T).ker,
      surfaceDensityFlux hc horient C ρ u.val (w : U).val =
        -(∑ i, ∫ x, chartReferenceForcing reference ρ F i x *
          W1p.value ((w : U).val i) x ∂(a).chartMeasure i))
    (htrace : T u = 0)
    (j : ι) (x : M) (hx : x ∈ (c j).innerSource)
    (_hxB : x ∈ (𝓡∂ 2).boundary M)
    (hC : ∀ k l, ContDiffOn ℝ 1 (fun q => C.coeff j q k l)
      (c j).coordinateClosure) :
    ∃ H : Opens E, (∀ z, z ∈ H ↔ 0 < z 0) ∧
    ∃ V : Opens E, ((c j).chart x).val ∈ V ∧
    ∃ (lam Lam : ℝ) (a' : E → Matrix (Fin 2) (Fin 2) ℝ) (K' : ℝ≥0)
      (w : W1p0 volume H 2) (g : Lp ℝ 2 ((volume : Measure E).restrict (H : Set E))),
      UniformlyEllipticOn H a' lam Lam ∧
      LipschitzWith K' (fun x => matrixBilinearForm (a' x)) ∧
      IsWeakSolutionDirichlet a' 0 0 g w ∧
      (∀ᵐ y ∂volume.restrict ((c j).domain ⊓ V), W1p.value w.val y = W1p.value (u.val j) y) ∧
      (∀ᵐ y ∂volume.restrict ((c j).domain ⊓ V), W1p.gradient w.val y = W1p.gradient (u.val j) y) := by
  obtain ⟨H, hH, V, hV, _, lam, Lam, a', K', w, g, ha', hK', hw, hv, hgrad, _, _⟩ :=
    surfaceDensityPoisson_chart_flatBoundary_globalWitness_of_zeroTrace_with_readings hc horient
      reference C hcover ρ hρ F u hu htrace j x hx _hxB hC
  exact ⟨H, hH, V, hV, lam, Lam, a', K', w, g, ha', hK', hw, hv, hgrad⟩

#print axioms surfaceDensityPoisson_chart_flatBoundary_globalWitness_of_zeroTrace_with_readings
#print axioms surfaceDensityPoisson_chart_flatBoundary_globalWitness_of_zeroTrace
end PLaplaceGenus.DirichletHolder
