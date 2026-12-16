import SurfaceDevelopingStrongChartPoisson
import SurfaceDevelopingLaplacianReadout
import SurfacePoissonInteriorRepresentative
import SurfacePoissonSmoothReadings
import SurfaceDevelopingAreaChart
import SurfaceFlatMetricCoefficient
import SurfaceHolderPoisson

noncomputable section

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set MeasureTheory Matrix TauCeti
open scoped NNReal ENNReal ContDiff Manifold Topology BigOperators Gradient Matrix

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
local notation "E" => ChartPlane
local notation "SB" => (𝓡∂ 2)
local notation "SR" => (𝓘(ℝ, ℝ))

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SB ∞ M]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp

/-- The actual flat weak Dirichlet solution has a smooth interior
representative that solves the coframe Poisson equation pointwise. -/
theorem exists_surfaceDevelopingPoisson_interior
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι SB M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (κ : M → E) (hκ : ContMDiff SB 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv SB 𝓘(ℝ, E) κ x))
    (hdet : ∀ i q, q ∈ (c i).domain →
      0 < (euclideanJacobian (fderiv ℝ (κ ∘ (c i).coordinates.symm) q)).det)
    (G : M → ℝ) (hG : ContMDiff SB SR ∞ G) :
    ∃ f : M → ℝ, ContMDiffOn SB SR ∞ f ((SB).interior M) ∧
      EqOn (surfaceDevelopingLaplacian κ f) G ((SB).interior M) := by
  let r := surfaceMetricInCharts_of_injectiveMfderiv c hc horient κ hκ hImm 1 Matrix.PosDef.one
  let C := SurfaceConductivityDensity.ofQuadraticMetric hc horient r (fun _ => 1)
    continuous_const (fun _ => zero_lt_one)
  let P (i : ι) (q : E) := surfaceDevelopingJacobian κ (c i) q
  have hmetric (i : ι) (q : E) : r.coeff i q = (P i q)ᵀ * 1 * P i q := rfl
  have harea (i : ι) (q : E) :
      surfaceDevelopingAreaDensity κ (c i) q = Real.sqrt (r.coeff i q).det :=
    surfaceDevelopingAreaDensity_eq_flatMetric c hc horient κ hκ hImm i q
  have hr (i : ι) (j k : Fin 2) : ContDiffOn ℝ ∞ (fun q => r.coeff i q j k) (c i).coordinateClosure :=
    contDiffOn_flatImmersionMetric_core_infty c hc κ hκ 1 r
      (fun i q hq => by
        rw [hmetric]
        dsimp only [P]
        rw [surfaceDevelopingJacobian_eq_fderiv κ hκ (c i) (hc i) hq])
      i j k
  have hC (i : ι) (j k : Fin 2) : ContDiffOn ℝ ∞ (fun q => C.coeff i q j k) (c i).domain := by
    have hdet₀ (q : E) (hq : q ∈ (c i).coordinateClosure) : 0 < (r.coeff i q).det :=
      (r.posDef i q hq).det_pos
    have hs := (contDiffOn_det_two (hr i)).sqrt (fun q hq => (hdet₀ q hq).ne')
    have hi := contDiffOn_inv_two_entry (hr i) (fun q hq => (hdet₀ q hq).ne') j k
    refine ((hs.mul hi).mono ((c i).domain_subset_coordinateClosure (hc i))).congr ?_
    intro q _
    change ((1 : ℝ) • conductivity 2 (r.coeff i q) 0) j k =
      Real.sqrt (r.coeff i q).det * (r.coeff i q)⁻¹ j k
    rw [one_smul, conductivity_two_eq]
    rfl
  let H : ChartHolder (1 : ℝ≥0) (fun i => (c i).coordinateClosure) := fun i =>
    holderOfContDiffOnCompactConvex (c i).isCompact_coordinateClosure
      (by rw [(c i).coordinateClosure_eq_closure_domain (hc i)]; exact (c i).convex_domain.closure)
      ((contDiffOn_coordinateClosure_infty_of_contMDiff c hc hG i).of_le (by simp)) le_rfl
  let F : SurfaceHolder c 1 := ⟨H, mem_compatibleChartHolder_iff.mpr
    (fun i j x y he => congrArg G he)⟩
  have hGread (i : ι) (q : (c i).coordinateClosure) :
      F.val i q = G ((c i).coordinates.symm q) := rfl
  obtain ⟨w, hw, -⟩ := existsUnique_surfaceDensityPoisson_of_HolderForcing hc horient
    C r hcover root hroot ρ hρ F
  let U := SobolevChartFamily.compatibleSubmodule (p := 2) (toSobolevChartFamily c hc horient) twoFinite
  let u : U := w.val
  have hforce (i : ι) : ContDiffOn ℝ ∞
      (fun q => -(Real.sqrt (r.coeff i q).det * domainRead (c i).coordinateClosure (F.val i) q))
      (c i).domain :=
    (contDiffOn_surfacePoissonForcing_core c hc r hr F hG hGread i).mono
      ((c i).domain_subset_coordinateClosure (hc i))
  choose v hv hval using fun i =>
    surfaceDensityPoisson_chart_exists_smooth hc horient r C hcover ρ hρ F u hw i (hC i) (hforce i)
  obtain ⟨f, hf, hfre⟩ := exists_surfaceSmoothInterior_of_chartRepresentatives c hc horient
    hcover u v hv hval
  have hstrong (i : ι) := surfaceDeveloping_chartPoisson_laplacian_of_weak_tests
    κ hκ hImm (c i) (hc i) (hdet i) (hv i)
    ((contDiffOn_coordinateClosure_infty_of_contMDiff c hc hG i).continuousOn.mono
      ((c i).domain_subset_coordinateClosure (hc i))) (fun φ hφ hφs => by
    have hweak := surfaceDensityPoisson_chart_weakEquation hc horient r C hcover ρ hρ
      F u hw i (c i).domain (c i).domain.isOpen Subset.rfl φ hφ hφs
    have hgrad := W1p.gradient_ae_eq_of_contDiffOn (u.val i) ((hv i).of_le (by simp)) (hval i)
    dsimp only at hweak ⊢
    refine (integral_congr_ae ?_).trans (hweak.trans ?_)
    · filter_upwards [hgrad] with q hq
      rw [hq]
      change fderiv ℝ φ q (WithLp.toLp 2 (conductivity 2 ((P i q)ᵀ * 1 * P i q) 0 *ᵥ
        WithLp.ofLp (∇ (v i) q))) = fderiv ℝ φ q (WithLp.toLp 2
          (((1 : ℝ) • conductivity 2 (r.coeff i q) 0) *ᵥ WithLp.ofLp (∇ (v i) q)))
      rw [one_smul, hmetric]
    · congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (c i).domain.isOpen.measurableSet] with q hq
      rw [harea i q, domainRead_of_mem _ _ ((c i).domain_subset_coordinateClosure (hc i) hq),
        hGread, Function.comp_apply])
  refine ⟨f, hf, ?_⟩
  intro x hx
  have hxcover : x ∈ ⋃ i, (c i).innerSource := by rw [hcover]; trivial
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxcover
  have hi' := (c i).innerSource_subset_source hi
  let q := (c i).coordinates x
  have hq : q ∈ (c i).domain := by
    change q ∈ ((c i).domain : Set E)
    rw [← (c i).coordinates_image_source_interior (hc i)]
    exact ⟨x, ⟨hi', hx⟩, rfl⟩
  have hqx : (c i).coordinates.symm q = x :=
    (c i).coordinates.left_inv (by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hi')
  rw [← hqx, surfaceDevelopingLaplacian_eq_chart c hc hcover κ hκ hImm hf i (hfre i) hq]
  exact hstrong i hq

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceDevelopingPoisson_interior
