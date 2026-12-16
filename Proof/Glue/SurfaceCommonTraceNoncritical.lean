import SurfaceCommonTraceBoundarySegment
import SurfaceCommonTraceNoncriticalConsumer
import Proof.Glue.SurfaceActualChartSignedIndex

noncomputable section

open Bundle Filter Function Set MeasureTheory TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Topology Matrix.Norms.Elementwise

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  [PreconnectedSpace M] [Fintype ι] [ChartedSpace H M] [IsManifold HS ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas H M)
  (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]

local instance : IsManifold 𝓘(ℝ, E₁) ∞ ((HS).boundary M) := isManifold_boundary M

local notation "P" => ENNReal.ofReal p
local notation "hP" => (ENNReal.one_lt_ofReal.mpr hp)
local notation "hTop" => ENNReal.ofReal_ne_top
local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := P) a hTop
local notation "T" => surfaceBoundaryTraceL c hc ho hP hTop

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

set_option maxHeartbeats 9800000 in
set_option synthInstance.maxHeartbeats 230000 in
set_option backward.isDefEq.respectTransparency false in
/-- Noncriticality of the first actual solution at the common smooth
trace transfers to the second from equality of the symmetric
responses. The sign homotopy and the negative indices are read from the
same global C¹ representatives. -/
theorem surfaceCommonTrace_noncriticalSecond_of_actualC1
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (o : Manifold.Orientation HS M (Fin 2))
    (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) ((HS).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (hκo : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation κ x)
    (hRef : ∀ j q, q ∈ (c j).domain → 0 < (fderiv ℝ (κ ∘ (c j).coordinates.symm) q).det)
    (g₀ g₁ : SurfaceMetricInCharts c) (σ₀ σ₁ : M → ℝ)
    (hσ₀ : Continuous σ₀) (hσ₁ : Continuous σ₁)
    (hσ₀P : ∀ x, 0 < σ₀ x) (hσ₁P : ∀ x, 0 < σ₁ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₀ u₁ : V) (hbase : T u₀ = T u₁)
    (hbaseSmooth : T u₀ ∈ smoothSurfaceTraceSubmodule c hc ho hTop hP)
    (hweak₀ : let part := surfaceWeightedPartition c hc ho g₀ σ₀ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₀.val w.val = 0)
    (hweak₁ : let part := surfaceWeightedPartition c hc ho g₁ σ₁ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₁.val w.val = 0)
    (hS : let E₀ := surfaceReducedEnergy hP hTop c hc ho g₀ σ₀ ρ hρ
      let energy₁ := surfaceReducedEnergy hP hTop c hc ho g₁ σ₁ ρ hρ
      ∀ k ∈ smoothSurfaceTraceSubmodule c hc ho hTop hP, ∃ Q : ℝ,
        Tendsto (symmetricSecondQuotient E₀ (T u₀) k) (𝓝[≠] 0) (𝓝 Q) ∧
        Tendsto (symmetricSecondQuotient energy₁ (T u₀) k) (𝓝[≠] 0) (𝓝 Q))
    (hA₀ : ∀ j, ContDiffOn ℝ 3
      (fun q => weightedPChartMatrix p (σ₀ ((c j).coordinates.symm q)) (g₀.coeff j q)) (c j).domain)
    (hA₁ : ∀ j, ContDiffOn ℝ 3
      (fun q => weightedPChartMatrix p (σ₁ ((c j).coordinates.symm q)) (g₁.coeff j q)) (c j).domain)
    (F₀ F₁ : M → ℝ) (hF₀ : ContMDiff HS IR 1 F₀) (hF₁ : ContMDiff HS IR 1 F₁)
    (hval₀ : ∀ i, (W1p.value (u₀.val i) : E → ℝ) =ᵐ[volume.restrict ((c i).domain : Set E)]
      F₀ ∘ (c i).coordinates.symm)
    (hval₁ : ∀ i, (W1p.value (u₁.val i) : E → ℝ) =ᵐ[volume.restrict ((c i).domain : Set E)]
      F₁ ∘ (c i).coordinates.symm)
    (hNC : ∀ x, mfderiv HS IR F₀ x ≠ 0)
    (hBoundary : ((HS).boundary M).Nonempty) :
    ∀ x, mfderiv HS IR F₁ x ≠ 0 := by
  have hImm (y : M) : Injective (mfderiv HS (𝓡 2) κ y) := by
    obtain ⟨A,hA,_⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).mp (hκo y)
    rw [← hA]
    exact A.injective
  have hSeg := surfaceBoundary_nonzero_differentialSegment_of_commonTrace hc ho hP hTop
    hinner root hroot g₀ g₁ σ₀ σ₁ hσ₀ hσ₁ hσ₀P hσ₁P ρ hρ u₀ u₁ hbase hbaseSmooth
    hweak₀ hweak₁ hS F₀ F₁ hF₀ hF₁ hval₀ hval₁ (fun x _ => hNC x)
  obtain ⟨z,hz⟩ := hBoundary
  have hz₁ : mfderiv HS IR F₁ z ≠ 0 := by
    have h := hSeg z hz 1 ⟨zero_le_one,le_rfl⟩
    dsimp only at h
    simpa only [sub_self,zero_smul,one_smul,zero_add] using h
  obtain ⟨x₀,hx₀,hx₀nc⟩ := exists_interior_developingCovector_ne_zero κ hκ hImm F₀ hF₀ (hNC z)
  obtain ⟨x₁,hx₁,hx₁nc⟩ := exists_interior_developingCovector_ne_zero κ hκ hImm F₁ hF₁ hz₁
  obtain ⟨hReg₀,_⟩ := surfaceWeakPChart_globalC1_offCritical_and_negative_indices
    hc ho hp hinner g₀ σ₀ hσ₀ hσ₀P ρ hρ u₀ hweak₀ hA₀ F₀ hF₀ hval₀ hx₀ hx₀nc
  obtain ⟨hReg₁,v,hv⟩ := surfaceWeakPChart_globalC1_offCritical_and_negative_indices
    hc ho hp hinner g₁ σ₁ hσ₁ hσ₁P ρ hρ u₁ hweak₁ hA₁ F₁ hF₁ hval₁ hx₁ hx₁nc
  exact surfaceCommonTrace_noncritical_of_actual_indices_and_signed_read hc hinner
    o lb hlb κ hκ hImm F₀ F₁ hF₀ hF₁ (hReg₀.mono fun x hx => ⟨hx,hNC x⟩) hReg₁
    hNC v hv hSeg (surfaceDevelopingCovector_signedIndex_lt_zero_of_reference_indices
      c hc hinner κ hκ o hκo hRef F₁ hF₁ v hv) ⟨z,hz⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceCommonTrace_noncriticalSecond_of_actualC1
