import SurfaceInteriorRegularityCoordinate
import SurfaceWeakPChartInteriorOffCriticalC3
import SurfaceWeakPChartSubquadraticOffCriticalC3

noncomputable section

open Filter Function Set MeasureTheory TopologicalSpace TauCeti Metric
open scoped ContDiff ENNReal Gradient Manifold Matrix.Norms.Elementwise Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart DirichletHolder
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ)

local notation "a" => toSobolevChartFamily c hc horient
local notation "E" => ChartPlane

private theorem one_lt_surfaceInteriorExponent {p : ℝ} (hp : 1 < p) :
    1 < ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 hp

include hc horient hcover in
set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- For every exponent greater than one an actual weak surface solution has
one C¹ representative in the interior, C³ away from its critical points. -/
theorem surfaceWeakPChart_exists_interior_regular
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (metric : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top)
    (hweak : let part := surfaceWeightedPartition c hc horient metric σ ρ hρ
      let T := surfaceBoundaryTraceL c hc horient (one_lt_surfaceInteriorExponent hp)
        ENNReal.ofReal_ne_top
      ∀ w : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top,
        T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (hA : ∀ i, ContDiffOn ℝ 3
      (fun q => weightedPChartMatrix p (σ ((c i).coordinates.symm q)) (metric.coeff i q))
      (c i).domain) :
    ∃ f : M → ℝ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f ((𝓡∂ 2).interior M) ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 3 f {x | x ∈ ((𝓡∂ 2).interior M) ∧ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x ≠ 0} ∧
      ∀ x ∈ ((𝓡∂ 2).interior M), ∃ (i : ι) (W : Set M), x ∈ W ∧ IsOpen W ∧ W ⊆ (c i).source ∧ W ⊆ ((𝓡∂ 2).interior M) ∧
        (W1p.value (u.val i) : E → ℝ) =ᵐ[
          volume.restrict (surfaceInteriorCoordinatePatch c i W)] f ∘ (c i).coordinates.symm := by
  classical
  let Read (i : ι) (W : Set M) (v : M → ℝ) :=
    (W1p.value (u.val i) : E → ℝ) =ᵐ[
      volume.restrict (surfaceInteriorCoordinatePatch c i W)] v ∘ (c i).coordinates.symm
  let Local (x : M) (i : ι) (W : Set M) (v : M → ℝ) :=
    x ∈ W ∧ IsOpen W ∧ W ⊆ (c i).source ∧ W ⊆ ((𝓡∂ 2).interior M) ∧ Read i W v ∧
      (∀ y ∈ W, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 v y) ∧
      (∀ y ∈ W, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) v y ≠ 0 →
        ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) 3 v y)
  have hlocal (x : ((𝓡∂ 2).interior M)) : ∃ i W v, Local x.val i W v := by
    have hxic : x.val ∈ ⋃ i, (c i).innerSource := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxic
    have hxsrc := (c i).innerSource_subset_source hi
    let q := (c i).coordinates x.val
    have hq : q ∈ (c i).domain := by
      change q ∈ ((c i).domain : Set E)
      rw [← (c i).coordinates_image_source_interior (hc i)]
      exact ⟨x.val, ⟨hxsrc, x.property⟩, rfl⟩
    obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp ((c i).domain.isOpen.mem_nhds hq)
    let r := ε / 2
    have hr : 0 < r := by dsimp [r]; positivity
    have hball : closedBall q r ⊆ (c i).domain :=
      (closedBall_subset_ball (show r < ε by dsimp [r]; linarith)).trans hεB
    have produce {B : Set E} (hB : IsOpen B) (hBd : B ⊆ (c i).domain) (hqB : q ∈ B)
        (v : E → ℝ) (hv₁ : ContDiffOn ℝ 1 v B)
        (hval : (W1p.value (u.val i) : E → ℝ) =ᵐ[volume.restrict B] v)
        (hv₃ : ContDiffOn ℝ 3 v (B ∩ {z | ∇ v z ≠ 0})) : ∃ i W v, Local x.val i W v := by
      obtain ⟨hW, hWs, _, hAE, h₁, h₃⟩ := surfaceInterior_regularCoordinatePatch c hc horient
        ENNReal.ofReal_ne_top u i hB hBd v hv₁ hval hv₃
      exact ⟨i, ((c i).source ∩ (c i).coordinates ⁻¹' B) ∩ ((𝓡∂ 2).interior M), v ∘ (c i).coordinates,
        ⟨⟨hxsrc, hqB⟩, x.property⟩, hW, hWs, inter_subset_right, hAE, h₁, h₃⟩
    by_cases hp₂ : 2 ≤ p
    · obtain ⟨v, hv₁, hv, _, hv₃⟩ := surfacePChart_exists_interior_contDiffOn_three_offCritical
        hc horient hp₂ metric σ hσ hσpos ρ hρ u hweak i (c i).domain le_rfl hr hball (hA i)
      exact produce isOpen_ball
        (ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hball))
        (mem_ball_self (by positivity)) v hv₁ hv hv₃
    · obtain ⟨v, hv₁, hv, _, hv₃⟩ :=
        surfacePChart_exists_interior_contDiffOn_three_offCritical_subquadratic
          hc horient hp (lt_of_not_ge hp₂) metric σ hσ hσpos ρ hρ u hweak i
          (c i).domain le_rfl hr hball (hA i)
      exact produce isOpen_ball
        (ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hball))
        (mem_ball_self (by positivity)) v hv₁ hv hv₃
  choose i W v h using hlocal
  have hWcover : (⋃ x, W x) = ((𝓡∂ 2).interior M) := by
    apply Subset.antisymm
    · exact iUnion_subset fun x => (h x).2.2.2.1
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, (h ⟨x, hx⟩).1⟩
  obtain ⟨f, hf₁, hf₃, hf⟩ := exists_surfaceInterior_regular_of_localRepresentatives c hc horient
    ENNReal.ofReal_ne_top u i W v (fun x => (h x).2.1) (fun x => (h x).2.2.1) hWcover
    (fun x => (h x).2.2.2.2.1) (fun x => (h x).2.2.2.2.2.1) (fun x => (h x).2.2.2.2.2.2)
  refine ⟨f, hf₁, hf₃, fun x hx => ?_⟩
  let k : ((𝓡∂ 2).interior M) := ⟨x, hx⟩
  obtain ⟨hk, hWk, hWs, hWi, hAE, _, _⟩ := h k
  refine ⟨i k, W k, hk, hWk, hWs, hWi, hAE.trans ?_⟩
  have hpatch := surfaceInteriorCoordinatePatch_isOpen c hc (i k) hWk hWs
  filter_upwards [ae_restrict_mem hpatch.measurableSet] with q hq
  obtain ⟨y, hy, rfl⟩ := hq
  have hsource : y ∈ (c (i k)).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using
      (c (i k)).source_subset (hWs hy.1)
  simp only [Function.comp_apply, (c (i k)).coordinates.left_inv hsource]
  exact (hf k hy.1).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceWeakPChart_exists_interior_regular
