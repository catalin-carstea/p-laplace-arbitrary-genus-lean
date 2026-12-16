import SurfacePoissonChartH1
import CompactMatrixEllipticity
import FlatBoundaryGlobalWitness

noncomputable section
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory TopologicalSpace Matrix TauCeti TauCeti.PDE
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

/-- First boundary H² gain for the actual surface chart weak solution. The
cutoff-zero-trace property and local Lipschitz coefficient bound are explicit. -/
theorem surfaceDensityPoisson_chart_flatBoundary_globalWitness_with_readings
    (reference : SurfaceMetricInCharts c) (C : SurfaceConductivityDensity c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (F : SurfaceHolder c α) (u : U)
    (hu : ∀ w : (T).ker,
      surfaceDensityFlux hc horient C ρ u.val (w : U).val =
        -(∑ i, ∫ x, chartReferenceForcing reference ρ F i x *
          W1p.value ((w : U).val i) x ∂(a).chartMeasure i))
    (j : ι) (H W V : Opens E) (K : ℝ≥0)
    (hgeom : ((c j).domain : Set E) ∩ W = (H : Set E) ∩ W)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (C.coeff j x))
      (((c j).domain : Set E) ∩ W))
    (hcut : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
      ∃ v : W1p0 volume (c j).domain 2,
        W1p.value v.val =ᵐ[volume.restrict (c j).domain] fun x => ψ x * W1p.value (u.val j) x)
    (hV : IsCompact (closure (V : Set E))) (hVW : closure (V : Set E) ⊆ W) :
    ∃ (lam Lam : ℝ) (a' : E → Matrix (Fin 2) (Fin 2) ℝ) (K' : ℝ≥0)
      (w : W1p0 volume H 2) (g : Lp ℝ 2 ((volume : Measure E).restrict (H : Set E))),
      UniformlyEllipticOn H a' lam Lam ∧
      LipschitzWith K' (fun x => matrixBilinearForm (a' x)) ∧
      IsWeakSolutionDirichlet a' 0 0 g w ∧
      (∀ᵐ x ∂volume.restrict ((c j).domain ⊓ V), W1p.value w.val x = W1p.value (u.val j) x) ∧
      (∀ᵐ x ∂volume.restrict ((c j).domain ⊓ V), W1p.gradient w.val x = W1p.gradient (u.val j) x) ∧
      EqOn a' (C.coeff j) ((c j).domain ⊓ V : Opens E) ∧
      (∀ᵐ x ∂volume.restrict ((c j).domain ⊓ V),
        g x = -(Real.sqrt (reference.coeff j x).det * domainRead (c j).coordinateClosure (F.val j) x)) := by
  let Ω := (c j).domain
  let f (x : E) := -(Real.sqrt (reference.coeff j x).det * domainRead (c j).coordinateClosure (F.val j) x)
  have hfC : ContinuousOn f (c j).coordinateClosure := by
    have hv : ContinuousOn (fun x => Real.sqrt (reference.coeff j x).det) (c j).coordinateClosure :=
      continuousOn_iff_continuous_domRestrict.mpr
        (Real.continuous_sqrt.comp ((reference.continuousOn j).domRestrict.matrix_det))
    exact (hv.mul (continuousOn_domainRead _ (F.val j).toBoundedContinuousFunction)).neg
  have hf : MemLp f 2 (volume.restrict (Ω : Set E)) :=
    hfC.memLp_restrict_of_subset_isCompact (μ := volume) (c j).isCompact_coordinateClosure Ω.isOpen.measurableSet
      ((c j).domain_subset_coordinateClosure (hc j)) 2
  let fL := hf.toLp f
  have heq : ∀ w : W1p0 volume Ω 2,
      energyFormH1 (C.coeff j) 0 0 (u.val j) w.val =
        ∫ x in Ω, fL x * W1p.value w.val x := by
    intro w
    rw [surfaceDensityPoisson_chart_energyFormH1 hc horient reference C hcover ρ hρ F u hu j w]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  obtain ⟨lam, Lam, hEll⟩ := exists_uniformlyEllipticOn_of_compact_posDef
    (c j).isCompact_coordinateClosure (C.continuousOn j) (C.posDef j)
  have hEll' : UniformlyEllipticOn ((Ω : Set E) ∩ W) (C.coeff j) lam Lam :=
    hEll.mono_set (fun x hx => (c j).domain_subset_coordinateClosure (hc j) hx.1)
  obtain ⟨a', K', w, g, ha', hK', hw, hv, hgrad, haEq, hg⟩ :=
    hEll'.exists_localized_weakSolution_of_flatBoundary_with_readings hgeom hK
      (b := 0) (c := 0) (by simp) (by simp) heq hcut hV hVW
  refine ⟨lam, Lam, a', K', w, g, ha', hK', hw, hv, hgrad, haEq, ?_⟩
  filter_upwards [hg, ae_restrict_of_ae_restrict_of_subset (show (Ω ⊓ V : Opens E) ≤ Ω from inf_le_left)
    hf.coeFn_toLp] with x hx hf'
  have hx' : g x = fL x := by simpa using hx
  exact hx'.trans hf'

theorem surfaceDensityPoisson_chart_flatBoundary_globalWitness
    (reference : SurfaceMetricInCharts c) (C : SurfaceConductivityDensity c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (F : SurfaceHolder c α) (u : U)
    (hu : ∀ w : (T).ker,
      surfaceDensityFlux hc horient C ρ u.val (w : U).val =
        -(∑ i, ∫ x, chartReferenceForcing reference ρ F i x *
          W1p.value ((w : U).val i) x ∂(a).chartMeasure i))
    (j : ι) (H W V : Opens E) (K : ℝ≥0)
    (hgeom : ((c j).domain : Set E) ∩ W = (H : Set E) ∩ W)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (C.coeff j x))
      (((c j).domain : Set E) ∩ W))
    (hcut : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
      ∃ v : W1p0 volume (c j).domain 2,
        W1p.value v.val =ᵐ[volume.restrict (c j).domain] fun x => ψ x * W1p.value (u.val j) x)
    (hV : IsCompact (closure (V : Set E))) (hVW : closure (V : Set E) ⊆ W) :
    ∃ (lam Lam : ℝ) (a' : E → Matrix (Fin 2) (Fin 2) ℝ) (K' : ℝ≥0)
      (w : W1p0 volume H 2) (g : Lp ℝ 2 ((volume : Measure E).restrict (H : Set E))),
      UniformlyEllipticOn H a' lam Lam ∧
      LipschitzWith K' (fun x => matrixBilinearForm (a' x)) ∧
      IsWeakSolutionDirichlet a' 0 0 g w ∧
      (∀ᵐ x ∂volume.restrict ((c j).domain ⊓ V), W1p.value w.val x = W1p.value (u.val j) x) ∧
      (∀ᵐ x ∂volume.restrict ((c j).domain ⊓ V), W1p.gradient w.val x = W1p.gradient (u.val j) x) := by
  obtain ⟨lam, Lam, a', K', w, g, ha', hK', hw, hv, hgrad, _, _⟩ :=
    surfaceDensityPoisson_chart_flatBoundary_globalWitness_with_readings hc horient reference C
      hcover ρ hρ F u hu j H W V K hgeom hK hcut hV hVW
  exact ⟨lam, Lam, a', K', w, g, ha', hK', hw, hv, hgrad⟩

#print axioms surfaceDensityPoisson_chart_flatBoundary_globalWitness_with_readings
#print axioms surfaceDensityPoisson_chart_flatBoundary_globalWitness
end PLaplaceGenus.DirichletHolder
