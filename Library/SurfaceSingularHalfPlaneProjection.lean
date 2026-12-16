import SurfaceSingularHalfPlaneLocalizedLimit
import SurfaceNoncriticalRectangle
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Filter Function Set MeasureTheory TopologicalSpace Matrix TauCeti Metric
open scoped Manifold ContDiff ENNReal Topology Gradient BigOperators ComplexConjugate

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private theorem one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_ne_top
local notation "T" => surfaceBoundaryTraceL c hc horient (p := 2) one_lt_two two_ne_top

include hc horient in
set_option maxHeartbeats 1800000 in
/-- Scalar multiples of a singular-admissible trial remain admissible. -/
theorem SurfaceSingularAdmissible.smul (part : (a).WeightedPartition) (u : Vp) (z : V₂)
    (hz : SurfaceSingularAdmissible hc horient hpTop part u z) (k : ℝ) :
    SurfaceSingularAdmissible hc horient hpTop part u (k • z) := by
  have hg (i : ι) : W1p.gradient ((k • z).val i) = k • W1p.gradient (z.val i) := by
    simp only [Submodule.coe_smul, Pi.smul_apply, ← W1p.gradientL_apply, map_smul]
  refine ⟨?_, ?_⟩
  · intro i
    have hgae := Lp.coeFn_smul k (W1p.gradient (z.val i))
    filter_upwards [hz.1 i, hgae] with q hqc hqg hqu
    rw [hg i, hqg]
    change k • W1p.gradient (z.val i) q = 0
    rw [hqc hqu, smul_zero]
  · intro i
    apply ((hz.2 i).const_mul (k ^ 2)).congr
    have hgae := Lp.coeFn_smul k (W1p.gradient (z.val i))
    filter_upwards [hgae] with q hqg
    unfold SobolevChartFamily.singularChartDensity
    rw [hg i, hqg]
    simp only [Pi.smul_apply, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring

section

variable [PreconnectedSpace M]

include hc horient in
set_option maxHeartbeats 4800000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A checked singular-admissible lift of a rectangle profile supplies a
one-dimensional projected family. Its value at one is the exact singular
trace-fiber infimum. -/
theorem exists_surfaceSingularRectangleProjected
    (hp : 1 < p) (hp₂ : p < 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (u : (a).compatibleSubmodule (p := p) hp₂.ne_top) {R : ℝ} (hR : 0 < R)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (hbound_g : ∀ i, ∀ᵐ q ∂(a).chartMeasure i,
      Real.sqrt (lengthSq (g.coeff i q) (WithLp.ofLp (W1p.gradient (u.val i) q))) ≤ R)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (f : ℝ → ℝ) (z : V₂)
    (hzT : HasSurfaceRectangleTrace hc horient j f z) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    SurfaceSingularAdmissible hc horient hp₂.ne_top part u z →
      ∃ (q : QuadraticForm ℝ ℝ) (v : ℝ →L[ℝ] V₂),
        (∀ k, SurfaceSingularAdmissible hc horient hp₂.ne_top part u (v k) ∧
          T (v k) = T (k • z) ∧ q k = surfaceSingularEnergy hc horient hp₂.ne_top part u (v k)) ∧
        (∀ k z', SurfaceSingularAdmissible hc horient hp₂.ne_top part u z' →
          T z' = T (k • z) → q k ≤ surfaceSingularEnergy hc horient hp₂.ne_top part u z') ∧
        q 1 = surfaceSingularRectangleInf hc horient hp₂.ne_top part u j f := by
  intro part hzA
  let L : ℝ →L[ℝ] V₂ := (ContinuousLinearMap.id ℝ ℝ).smulRight z
  have hL (k : ℝ) : SurfaceSingularAdmissible hc horient hp₂.ne_top part u (L k) :=
    SurfaceSingularAdmissible.smul hc horient hp₂.ne_top part u z hzA k
  obtain ⟨q, v, hv, hmin⟩ := exists_surfaceSingular_quadraticProjection hc horient hp hp₂
    hinner root hroot g σ hσ hσpos ρ hρ u hR hbound_g L hL
  have hv' (k : ℝ) : SurfaceSingularAdmissible hc horient hp₂.ne_top part u (v k) ∧
      T (v k) = T (k • z) ∧ q k = surfaceSingularEnergy hc horient hp₂.ne_top part u (v k) := hv k
  have hmin' (k : ℝ) (z' : V₂) (hz : SurfaceSingularAdmissible hc horient hp₂.ne_top part u z')
      (ht : T z' = T (k • z)) : q k ≤ surfaceSingularEnergy hc horient hp₂.ne_top part u z' :=
    (hmin k z' hz ht).1
  refine ⟨q, v, hv', hmin', ?_⟩
  have hT : T (v 1) = T z := by simpa only [one_smul] using (hv' 1).2.1
  exact (surfaceSingularRectangleInf_eq_projected hc horient hp₂.ne_top part u j f z (v 1)
    hzT (hv' 1).1 hT (q 1) (hv' 1).2.2 (fun z' hz ht =>
      hmin' 1 z' hz (by simpa only [one_smul] using ht))).symm

include hc horient in
set_option maxHeartbeats 4100000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Every sufficiently small trace in the shrinking rectangle is attained
by a genuine singular projected solution. The values of those projections
at the prescribed trace converge to the frozen conductivity determinant. -/
theorem exists_surfaceSingularProjected_local_limit
    (hp : 1 < p) (hp₂ : p < 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (u : (a).compatibleSubmodule (p := p) hp₂.ne_top) {U : Set M}
    (v : SurfaceNoncriticalPatch hc horient hp₂.ne_top u U)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    {B : ℝ} (hB : 0 < B)
    (hbound : ∀ i, ∀ᵐ q ∂(a).chartMeasure i,
      Real.sqrt (lengthSq (g.coeff i q) (WithLp.ofLp (W1p.gradient (u.val i) q))) ≤ B)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (hface : r.face ⊆ (c j).innerBoundaryWindow)
    (hU : MapsTo ((c j).coordinates.symm ∘ chartProductCoordinates.symm) r.closedPositive U)
    {y₀ : ℝ} (hy₀ : y₀ ∈ r.face)
    (η : SchwartzMap ℝ ℂ) (hηr : ∀ y, conj (η y) = η y) (R₀ : ℝ)
    (hη : ∀ y, R₀ ≤ |y| → η y = 0) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let A₀ := v.coeff g σ j (chartProductCoordinates.symm (0, y₀))
    ∃ F : ℝ → ℝ, Tendsto F (𝓝[Ioi 0] 0)
        (𝓝 (Real.sqrt A₀.det * ∫ ξ, |ξ| * ‖angularSchwartzFourier η ξ‖ ^ (2 : ℕ))) ∧
      ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0,
        ∃ (z : V₂) (q : QuadraticForm ℝ ℝ) (w : ℝ →L[ℝ] V₂),
          HasSurfaceRectangleTrace hc horient j (fun y => (η (ε⁻¹ * (y - y₀))).re) z ∧
          (∀ k, SurfaceSingularAdmissible hc horient hp₂.ne_top part u (w k) ∧
            T (w k) = T (k • z) ∧ q k = surfaceSingularEnergy hc horient hp₂.ne_top part u (w k)) ∧
          (∀ k z', SurfaceSingularAdmissible hc horient hp₂.ne_top part u z' →
            T z' = T (k • z) → q k ≤ surfaceSingularEnergy hc horient hp₂.ne_top part u z') ∧
          F ε = q 1 := by
  intro part A₀
  let f := fun (ε : ℝ) (y : ℝ) => (η (ε⁻¹ * (y - y₀))).re
  let F := fun ε => surfaceSingularRectangleInf hc horient hp₂.ne_top part u j (f ε)
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp₂.ne_top hp
  have hp₂R : p.toReal < 2 := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono two_ne_top hp₂
  refine ⟨F, tendsto_surfaceSingularRectangleInf_dilation hc horient hp₂.ne_top hpR hp₂R
    u v g σ hσ hσpos ρ hρ j r hface hU hy₀ η hηr R₀ hη, ?_⟩
  let R := max 1 (R₀ + 1)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hRη (y : ℝ) (hy : R < |y|) : η y = 0 :=
    hη y ((show R₀ ≤ R from (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)).trans hy.le)
  filter_upwards [eventually_exists_surfaceSingularHalfPlanePrimalTrial hc horient hp₂.ne_top hpR hp₂R
    u v g σ hσ hσpos ρ hρ j r hU hy₀ η hR hRη] with ε hε
  obtain ⟨z, hzA, hzT, _⟩ := hε
  obtain ⟨q, w, hw, hmin, hF⟩ := exists_surfaceSingularRectangleProjected hc horient hp hp₂
    hinner root hroot u hB g σ hσ hσpos hbound ρ hρ j (f ε) z hzT hzA
  exact ⟨z, q, w, hzT, hw, hmin, hF.symm⟩

end

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceSingularRectangleProjected

#print axioms PLaplaceGenus.exists_surfaceSingularProjected_local_limit
