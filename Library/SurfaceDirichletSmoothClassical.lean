import SurfacePoissonChartH1
import SurfaceStokesGreen
import SurfaceJetsFromSmooth
import PlanarFlatBoundarySmooth
import PlanarWeakEquationRestriction

/-!
# The classical density equation for a smooth weak solution

If a weak solution `u` of `div (C ∇u) = 0` (flux zero against every trace-zero
test section) is represented by a smooth surface function `ū`, then `ū` solves
`div (Cₖ ∇ūₖ) = 0` classically at every point of every open chart half ball.
The chart weak equation is integrated by parts on small balls against interior
test functions and the fundamental lemma of the calculus of variations is applied.
-/

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function MeasureTheory TopologicalSpace Matrix TauCeti TauCeti.PDE
open scoped NNReal ENNReal Manifold ContDiff BigOperators Distributions Gradient InnerProductSpace Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart DirichletHolder
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a
  (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ⊤)
local notation "T" => surfaceBoundaryTraceL c hc horient (p := (2 : ℝ≥0∞))
  (by norm_num : (1 : ℝ≥0∞) < 2) (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ⊤)
local notation "E" => ChartPlane
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

include hc horient in
/-- The chart weak equation of a weak solution of `div (C ∇u) = 0`. -/
theorem surfaceDensity_chart_energyFormH1_eq_zero [CompactSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (C : SurfaceConductivityDensity c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V) (hu : ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C ρ u.val w.val = 0)
    (k : ι) (w : W1p0 volume (c k).domain 2) :
    energyFormH1 (C.coeff k) 0 0 (u.val k) w.val = 0 := by
  obtain ⟨reference, -⟩ := exists_smooth_surfaceMetricInCharts hc
  have h0 (i : ι) (x : (c i).coordinateClosure) : (0 : SurfaceHolder c 1).val i x = 0 := by
    rfl
  have hd (i : ι) : domainRead (c i).coordinateClosure (fun x => (0 : SurfaceHolder c 1).val i x) = 0 := by
    funext y
    by_cases hy : y ∈ (c i).coordinateClosure
    · rw [domainRead_of_mem _ _ hy, h0]; rfl
    · simp [domainRead, hy]
  have h := surfaceDensityPoisson_chart_energyFormH1 hc horient reference C hcover ρ hρ
    (0 : SurfaceHolder c 1) u (fun w => by
      rw [hu (w : V) w.property]
      simp only [chartReferenceForcing]
      simp only [show ∀ i, domainRead (c i).coordinateClosure (fun x => (0 : SurfaceHolder c 1).val i x) = 0
        from hd]
      simp) k w
  rw [h]
  simp only [show domainRead (c k).coordinateClosure (fun x => (0 : SurfaceHolder c 1).val k x) = 0
    from hd k]
  simp

include hc horient in
/-- **Classical equation from the weak equation.** A weak solution of
`div (C ∇u) = 0` represented by a smooth surface function `ū` solves the
density equation classically on every open chart half ball. -/
theorem chartDivergence_eq_zero_of_weak_smooth [CompactSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V) (hu : ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C ρ u.val w.val = 0)
    {ū : M → ℝ} (hū : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ū)
    (hū' : ∀ i, (W1p.value (u.1 i) : E → ℝ) =ᵐ[volume.restrict ((c i).domain : Set E)]
      ū ∘ (c i).coordinates.symm)
    (k : ι) (q : E) (hq : q ∈ (c k).domain) :
    chartDivergence (fun x => C.coeff k x *ᵥ surfaceChartCovector ū (c k) x) q = 0 := by
  let D0 : Opens E := (c k).domain
  let g : E → ℝ := ū ∘ (c k).coordinates.symm
  have hD0K : (D0 : Set E) ⊆ (c k).coordinateClosure := (c k).domain_subset_coordinateClosure (hc k)
  have hg : ContDiffOn ℝ ∞ g D0 :=
    (contDiffOn_coordinateClosure_infty_of_contMDiff c hc hū k).mono hD0K
  have hA : ∀ i l, ContDiffOn ℝ ∞ (fun x => C.coeff k x i l) D0 := fun i l => (hC k i l).mono hD0K
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (D0.isOpen.mem_nhds hq)
  let Ω : Opens E := ⟨ball q r, isOpen_ball⟩
  have hΩD : Ω ≤ D0 := fun y hy => hball (ball_subset_closedBall hy)
  have hΩcl : closure (Ω : Set E) ⊆ closedBall q r := closure_ball_subset_closedBall
  have hΩc : IsCompact (closure (Ω : Set E)) :=
    (isCompact_closedBall q r).of_isClosed_subset isClosed_closure hΩcl
  obtain ⟨G, hGv, hGe⟩ := planar_smooth_energy_forcing D0.isOpen hΩc (hΩcl.trans hball) hA hg
  let ur := W1p.restrictL hΩD (u.val k)
  have hGu : G = ur := by
    apply W1p.ext_value
    apply Lp.ext
    exact Filter.EventuallyEq.trans hGv (Filter.EventuallyEq.trans
      (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hΩD (hū' k)))
      (Filter.EventuallyEq.symm (W1p.value_restrictL_ae hΩD (u.val k))))
  have hloc : ∀ v : W1p0 volume Ω 2, energyFormH1 (C.coeff k) 0 0 ur v.val =
      ∫ x in Ω, (0 : E → ℝ) x * W1p.value v.val x :=
    energyFormH1_restrictL_eq_setIntegral hΩD (f := 0) (fun w => by
      rw [surfaceDensity_chart_energyFormH1_eq_zero hc horient hcover C ρ hρ u hu k w]
      simp)
  have htest := (planar_weak_equation_testFunction_iff hΩc
    (fun i l => (hA i l).continuousOn.mono (hΩcl.trans hball)) ur
    (0 : Lp ℝ 2 (volume.restrict (Ω : Set E)))).2 (fun v => by
      rw [hloc v]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E))] with x hx
      rw [hx])
  let Dfun : E → ℝ := fun x =>
    -∑ i, ∑ l, fderiv ℝ (fun y => C.coeff k y i l * fderiv ℝ g y (b l)) x (b i)
  have hψ (i l : Fin 2) : ContDiffOn ℝ ∞ (fun y => C.coeff k y i l * fderiv ℝ g y (b l)) D0 :=
    (hA i l).mul ((hg.fderiv_of_isOpen D0.isOpen (by simp)).clm_apply contDiffOn_const)
  have hDsmooth : ContDiffOn ℝ ∞ Dfun D0 :=
    (ContDiffOn.sum fun i _ => ContDiffOn.sum fun l _ =>
      (((hψ i l).fderiv_of_isOpen D0.isOpen (by simp)).clm_apply contDiffOn_const)).neg
  have hDcont : ContinuousOn Dfun Ω := hDsmooth.continuousOn.mono hΩD
  have hint : ∀ φ : 𝓓(Ω, ℝ), ∫ x, (φ : E → ℝ) x • Dfun x = 0 := by
    intro φ
    have h1 := hGe φ
    rw [hGu, htest φ] at h1
    rw [← h1, ← setIntegral_smul_eq_integral_smul (μ := volume)
      (w := ((0 : Lp ℝ 2 (volume.restrict (Ω : Set E))) : E → ℝ)) φ]
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E))] with x hx
    rw [hx]
    simp
  have hae := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hDcont.locallyIntegrableOn Ω.isOpen.measurableSet)
    (fun ψ hψd hψc hψs => hint ⟨ψ, hψd, hψc, hψs⟩)
  have hEq : EqOn Dfun 0 Ω := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ Ω.isOpen hDcont continuousOn_const
    rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards [hae] with x hx hxΩ
    exact hx hxΩ
  have hDq : Dfun q = 0 := hEq (mem_ball_self hr)
  -- identify the divergence with `-Dfun`
  have hdiff (i l : Fin 2) : DifferentiableAt ℝ (fun y => C.coeff k y i l * fderiv ℝ g y (b l)) q :=
    ((hψ i l).contDiffAt (D0.isOpen.mem_nhds hq)).differentiableAt (by simp)
  have hev (i : Fin 2) : (fun x => (C.coeff k x *ᵥ surfaceChartCovector ū (c k) x) i) =ᶠ[𝓝 q]
      fun x => ∑ l, C.coeff k x i l * fderiv ℝ g x (b l) := by
    filter_upwards [D0.isOpen.mem_nhds hq] with x hx
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [PLaplaceGenus.surfaceChartCovector_eq_fderiv c hc hū hx l, EuclideanSpace.basisFun_apply]
  have hDiv : chartDivergence (fun x => C.coeff k x *ᵥ surfaceChartCovector ū (c k) x) q = -Dfun q := by
    simp only [Dfun, neg_neg, chartDivergence]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hev i).fderiv_eq, fderiv_fun_sum (fun l _ => hdiff i l), _root_.sum_apply,
      EuclideanSpace.basisFun_apply]
  rw [hDiv, hDq, neg_zero]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDensity_chart_energyFormH1_eq_zero
#print axioms PLaplaceGenus.chartDivergence_eq_zero_of_weak_smooth
