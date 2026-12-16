import SurfacePoissonChartEquation
import ChartWeakDivergenceStrong

noncomputable section

set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric Function MeasureTheory TopologicalSpace Matrix TauCeti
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

/-- The actual continuous forcing of a weak Poisson solution is unique.
Compactly supported chart tests identify it on the interior and continuity
fixes the values on the closed cores. -/
theorem surfaceDensityPoisson_forcing_unique
    (reference : SurfaceMetricInCharts c) (C : SurfaceConductivityDensity c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (F G : SurfaceHolder c α) (u : U)
    (h : ∀ H ∈ ({F, G} : Set (SurfaceHolder c α)), ∀ w : (T).ker,
      surfaceDensityFlux hc horient C ρ u.val (w : U).val =
        -(∑ i, ∫ x, chartReferenceForcing reference ρ H i x *
          W1p.value ((w : U).val i) x ∂(a).chartMeasure i)) :
    F = G := by
  apply Subtype.ext
  funext i
  let Ω : Set E := (c i).domain
  let K := (c i).coordinateClosure
  let R (x : E) := Real.sqrt (reference.coeff i x).det
  let Rf (H : SurfaceHolder c α) (x : E) := R x * domainRead K (H.val i) x
  have hR : ContinuousOn R K := continuousOn_iff_continuous_domRestrict.mpr
    (Real.continuous_sqrt.comp ((reference.continuousOn i).domRestrict.matrix_det))
  have hcont H : ContinuousOn (Rf H) Ω :=
    (hR.mul (continuousOn_domainRead K (H.val i).toBoundedContinuousFunction)).mono
      ((c i).domain_subset_coordinateClosure (hc i))
  have heq : EqOn (Rf F) (Rf G) Ω := by
    apply eqOn_of_smooth_test_integrals (c i).domain.isOpen (hcont F) (hcont G)
    intro φ hφ _ hφΩ
    have he (H : SurfaceHolder c α) (hH : H ∈ ({F, G} : Set (SurfaceHolder c α))) :
        (∫ q in Ω, fderiv ℝ φ q (WithLp.toLp 2 (C.coeff i q *ᵥ
          WithLp.ofLp (W1p.gradient (u.val i) q)))) = -(∫ q in Ω, φ q * Rf H q) := by
      have hEq := surfaceDensityPoisson_chart_weakEquation hc horient reference C hcover ρ hρ H
        u (h H hH) i Ω (c i).domain.isOpen Subset.rfl φ hφ hφΩ
      rw [show (∫ q in Ω, φ q * Rf H q) = ∫ q in Ω, Rf H q * φ q from
        integral_congr_ae (Eventually.of_forall fun q => mul_comm ..)]
      exact hEq
    exact neg_injective ((he F (by simp)).symm.trans (he G (by simp)))
  have hSub : Ω ⊆ K := (c i).domain_subset_coordinateClosure (hc i)
  let S : Set K := Subtype.val ⁻¹' Ω
  have hS : Dense S := by
    apply Subtype.dense_iff.mpr
    have hs : Subtype.val '' S = Ω := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · intro hy
        exact ⟨⟨y, hSub hy⟩, hy, rfl⟩
    rw [hs, ← (c i).coordinateClosure_eq_closure_domain (hc i)]
  apply HolderSpace.ext
  intro x
  have hReads : (fun y => F.val i y) = fun y => G.val i y :=
    Continuous.ext_on hS (F.val i).continuous (G.val i).continuous (fun y hy => by
      have hEq := heq hy
      change R y * domainRead K (F.val i) y = R y * domainRead K (G.val i) y at hEq
      rw [domainRead_of_mem _ _ y.2, domainRead_of_mem _ _ y.2] at hEq
      exact mul_left_cancel₀ (Real.sqrt_pos.2 ((reference.posDef i y y.2).det_pos)).ne' hEq)
  exact congrFun hReads x

#print axioms surfaceDensityPoisson_forcing_unique

end PLaplaceGenus.DirichletHolder
