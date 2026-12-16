import ReconstructionCallers
import Proof.Glue.SurfaceSmoothSeedLinearizedDN

/-!
# The transfer premises of the reconstruction from the local noncriticality transfer

`ReconstructionNoncriticalTransferPremise` (Theorem 1.1) and
`ReconstructionResponseTransferPremise` (Theorem 1.6) follow from the checked local producer
`exists_commonLinearizedDN_noncriticalSecond_of_equalData`. The second solution is the
variational minimizer of the second metric in the trace fiber of the first solution.

The adapters keep the producer's hypotheses: `p ≠ 2`, smooth metrics, an oriented boundary
lift, and a global smooth developing map `κ` with positive Jacobian in every chart.
-/

noncomputable section

open Bundle Filter Function Set MeasureTheory TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "IR" => 𝓘(ℝ, ℝ)

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Fintype ι] [ChartedSpace H M] [IsManifold HS ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas H M)
  (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

local instance reconstructionLocalBoundaryManifold :
    IsManifold 𝓘(ℝ, E₁) ∞ ((HS).boundary M) := isManifold_boundary M

set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Core form, with a real exponent: from the data of Theorem 1.1 or of Theorem 1.6 at the
trace of a noncritical first solution, the second minimizer with that trace is noncritical. -/
theorem reconstructionLocal_transfer_real
    {r : ℝ} (hr : 1 < r) [Fact (1 ≤ ENNReal.ofReal r)] (hr₂ : r ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (o : Manifold.Orientation HS M (Fin 2))
    (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) ((HS).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (hκo : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation κ x)
    (hRef : ∀ j q, q ∈ (c j).domain → 0 < (fderiv ℝ (κ ∘ (c j).coordinates.symm) q).det)
    (hBoundary : ((HS).boundary M).Nonempty)
    (g₁ g₂ : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₁ : SobolevChartFamily.compatibleSubmodule (p := ENNReal.ofReal r)
      (toSobolevChartFamily c hc ho) ENNReal.ofReal_ne_top) (F₁ : M → ℝ)
    (hs₁ : surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hr) ENNReal.ofReal_ne_top u₁ ∈
      smoothSurfaceTraceSubmodule c hc ho ENNReal.ofReal_ne_top (ENNReal.one_lt_ofReal.mpr hr))
    (hw₁ : ReconstructionWeakSolution hc ho (ENNReal.one_lt_ofReal.mpr hr) ENNReal.ofReal_ne_top
      g₁.toContinuousRiemannianMetric ρ hρ u₁)
    (hn₁ : ReconstructionNoncriticalRep hc ho ENNReal.ofReal_ne_top u₁ F₁)
    (hdata :
      let energy₁ := reconstructionEnergy hc ho (ENNReal.one_lt_ofReal.mpr hr) ENNReal.ofReal_ne_top
        g₁.toContinuousRiemannianMetric ρ hρ
      let energy₂ := reconstructionEnergy hc ho (ENNReal.one_lt_ofReal.mpr hr) ENNReal.ofReal_ne_top
        g₂.toContinuousRiemannianMetric ρ hρ
      (∀ k, fderiv ℝ energy₁ k = fderiv ℝ energy₂ k) ∨
        ∀ k ∈ smoothSurfaceTraceSubmodule c hc ho ENNReal.ofReal_ne_top
            (ENNReal.one_lt_ofReal.mpr hr), ∃ Q : ℝ,
          Tendsto (symmetricSecondQuotient energy₁
            (surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hr) ENNReal.ofReal_ne_top u₁) k)
            (𝓝[≠] 0) (𝓝 Q) ∧
          Tendsto (symmetricSecondQuotient energy₂
            (surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hr) ENNReal.ofReal_ne_top u₁) k)
            (𝓝[≠] 0) (𝓝 Q)) :
    ∃ (u₂ : SobolevChartFamily.compatibleSubmodule (p := ENNReal.ofReal r)
        (toSobolevChartFamily c hc ho) ENNReal.ofReal_ne_top) (F₂ : M → ℝ),
      surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hr) ENNReal.ofReal_ne_top u₂ =
        surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hr) ENNReal.ofReal_ne_top u₁ ∧
      ReconstructionWeakSolution hc ho (ENNReal.one_lt_ofReal.mpr hr) ENNReal.ofReal_ne_top
        g₂.toContinuousRiemannianMetric ρ hρ u₂ ∧
      ReconstructionNoncriticalRep hc ho ENNReal.ofReal_ne_top u₂ F₂ := by
  -- The second solution: the minimizing lift of the first trace for `g₂`.
  obtain ⟨minimizer, hT, _, _, _, hFlux, _⟩ :=
    surfaceReducedEnergy_spec (ENNReal.one_lt_ofReal.mpr hr) ENNReal.ofReal_ne_top c hc ho
      hinner root hroot (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric)
      (fun _ => 1) continuous_const (fun _ => zero_lt_one) ρ hρ
  set T := surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hr) ENNReal.ofReal_ne_top
  set u₂ := minimizer (T u₁)
  have hbase : T u₁ = T u₂ := (hT (T u₁)).symm
  have hw₂ : ReconstructionWeakSolution hc ho (ENNReal.one_lt_ofReal.mpr hr) ENNReal.ofReal_ne_top
      g₂.toContinuousRiemannianMetric ρ hρ u₂ := by
    intro w hw
    rw [← hFlux (T u₁) w, hw, map_zero]
  -- A smooth surface function with the same trace.
  obtain ⟨z, ⟨f, hf, hz⟩, hzT⟩ :=
    (mem_smoothSurfaceTraceSubmodule c hc ho ENNReal.ofReal_ne_top
      (ENNReal.one_lt_ofReal.mpr hr) (T u₁)).mp hs₁
  obtain ⟨hF₁, hnc₁, hval₁⟩ := hn₁
  obtain ⟨F₂, hF₂, hnc₂, hval₂, -⟩ :=
    exists_commonLinearizedDN_noncriticalSecond_of_equalData hc ho hr hr₂
      hinner root hroot o lb hlb κ hκ hκo hRef g₁ g₂ (fun _ => 1) (fun _ => 1)
      contMDiff_const contMDiff_const (fun _ => zero_lt_one) (fun _ => zero_lt_one) ρ hρ
      u₁ u₂ z hbase hzT.symm hf hz hw₁ hw₂ F₁ hF₁ hval₁ hnc₁ hBoundary hdata
  exact ⟨u₂, F₂, hbase.symm, hw₂, hF₂, hnc₂, hval₂⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

/-- **`ReconstructionNoncriticalTransferPremise` (Theorem 1.1) from the local transfer.** -/
theorem reconstructionNoncriticalTransferPremise_of_developing
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (o : Manifold.Orientation HS M (Fin 2))
    (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) ((HS).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (hκo : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation κ x)
    (hRef : ∀ j q, q ∈ (c j).domain → 0 < (fderiv ℝ (κ ∘ (c j).coordinates.symm) q).det)
    (hBoundary : ((HS).boundary M).Nonempty)
    (g₁ g₂ : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _)) :
    ReconstructionNoncriticalTransferPremise hc ho hp hpTop
      g₁.toContinuousRiemannianMetric g₂.toContinuousRiemannianMetric := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, p = ENNReal.ofReal r := ⟨p.toReal, (ENNReal.ofReal_toReal hpTop).symm⟩
  have hr : 1 < r := ENNReal.one_lt_ofReal.mp hp
  have hr₂ : r ≠ 2 := by rintro rfl; exact hp₂ (by simp)
  intro ρ hρ hE u₁ F₁ hs₁ hw₁ hn₁
  exact reconstructionLocal_transfer_real hc ho hr hr₂ hinner root hroot o lb hlb κ hκ hκo hRef
    hBoundary g₁ g₂ ρ hρ u₁ F₁ hs₁ hw₁ hn₁ (Or.inl hE)

/-- **`ReconstructionResponseTransferPremise` (Theorem 1.6) from the local transfer.** -/
theorem reconstructionResponseTransferPremise_of_developing
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (o : Manifold.Orientation HS M (Fin 2))
    (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) ((HS).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (hκo : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation κ x)
    (hRef : ∀ j q, q ∈ (c j).domain → 0 < (fderiv ℝ (κ ∘ (c j).coordinates.symm) q).det)
    (hBoundary : ((HS).boundary M).Nonempty)
    (g₁ g₂ : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _)) :
    ReconstructionResponseTransferPremise hc ho hp hpTop
      g₁.toContinuousRiemannianMetric g₂.toContinuousRiemannianMetric := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, p = ENNReal.ofReal r := ⟨p.toReal, (ENNReal.ofReal_toReal hpTop).symm⟩
  have hr : 1 < r := ENNReal.one_lt_ofReal.mp hp
  have hr₂ : r ≠ 2 := by rintro rfl; exact hp₂ (by simp)
  intro ρ hρ u₁ F₁ hs₁ hw₁ hn₁ hS
  exact reconstructionLocal_transfer_real hc ho hr hr₂ hinner root hroot o lb hlb κ hκ hκo hRef
    hBoundary g₁ g₂ ρ hρ u₁ F₁ hs₁ hw₁ hn₁ (Or.inr hS)

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionNoncriticalTransferPremise_of_developing
#print axioms PLaplaceGenus.reconstructionResponseTransferPremise_of_developing
