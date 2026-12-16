import Proof.Glue.G17Decompose

/-!
# Theorem 1.7: premise P4 (`PhaseSign17`)

A smooth immersion `k'` that is positive in the reference charts `c` is positive in every
preferred chart `extChartAt y` whose reading of another smooth `k`, positive in the charts `c`, is
positive.  At an interior point of the half-plane the chart Jacobian of `k` (resp. `k'`) in the
preferred chart is the product of its Jacobian in a reference chart and the Jacobian of the
transition (`prefDet_eq_chartDet_mul`); at a boundary point the sign follows by continuity of
the Jacobian on the chart target and its non-vanishing (immersion).
-/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix Topology
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus.Decompose17

open RelativelyCompactSurfaceChart ImmersionGlue

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "IA" => 𝓡 2

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold HS ∞ M]

set_option maxHeartbeats 2000000 in
/-- Chain rule for the Jacobian at an interior point of a preferred chart. -/
theorem prefDet_eq_chartDet_mul (K : M → E) (hK : ContMDiff HS IA ∞ K)
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M) (y : M) {z : E}
    (hz : z ∈ (extChartAt HS y).target) (hz0 : 0 < z 0)
    (hzc : (extChartAt HS y).symm z ∈ c.source) :
    (HS).extendCoordChange (chartAt H y) c.chart z ∈ c.domain ∧
    (fderivWithin ℝ (K ∘ (extChartAt HS y).symm) (extChartAt HS y).target z).det =
      chartDet K c ((HS).extendCoordChange (chartAt H y) c.chart z) *
        (fderiv ℝ ((HS).extendCoordChange (chartAt H y) c.chart) z).det := by
  set τ := (HS).extendCoordChange (chartAt H y) c.chart with hτ
  set ψ := extChartAt HS y with hψ
  have hint : z ∈ interior (range HS) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hz0
  have hnhds : 𝓝[range HS] z = 𝓝 z := nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.mp hint)
  have hTn : ψ.target ∈ 𝓝 z := by
    have h := extChartAt_target_mem_nhdsWithin_of_mem (I := HS) hz
    rwa [hnhds] at h
  have hx'y : ψ.symm z ∈ (chartAt H y).source := by
    have h := ψ.map_target hz
    rwa [hψ, extChartAt_source] at h
  have hxc : ψ.symm z ∈ c.chart.source := c.source_subset hzc
  have hzτ : z ∈ τ.source := by
    rw [hτ, ModelWithCorners.extendCoordChange, PartialEquiv.trans_source]
    refine ⟨?_, ?_⟩
    · simpa [hψ, extChartAt] using hz
    · simpa [hψ, extChartAt, OpenPartialHomeomorph.extend_source] using hxc
  have hτn : τ.source ∈ 𝓝 z := by
    have h := (HS).extendCoordChange_source_mem_nhdsWithin hzτ
    rwa [hnhds] at h
  have hψz : ψ (ψ.symm z) = z := ψ.right_inv hz
  have hinterior : ψ.symm z ∈ (HS).interior M := by
    have h := (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := HS) (n := ∞) (by simp)
      (chart_mem_atlas H y) hx'y).2
    apply h
    change ψ (ψ.symm z) ∈ interior ψ.target
    rw [hψz]
    exact mem_interior_iff_mem_nhds.mpr hTn
  have hτz : τ z = c.coordinates (ψ.symm z) := rfl
  have hdom : τ z ∈ c.domain := by
    have h : τ z ∈ c.coordinates '' (c.source ∩ (HS).interior M) :=
      ⟨ψ.symm z, ⟨hzc, hinterior⟩, hτz.symm⟩
    rw [c.coordinates_image_source_interior hc] at h
    exact h
  refine ⟨hdom, ?_⟩
  have he := IsManifold.chart_mem_maximalAtlas (I := HS) (n := ∞) y
  have he' := IsManifold.subset_maximalAtlas (I := HS) (n := ∞) hc
  have hDτ : DifferentiableAt ℝ τ z :=
    (((HS).contDiffOn_extendCoordChange he he' z hzτ).contDiffAt hτn).differentiableAt (by simp)
  have hDK : DifferentiableAt ℝ (K ∘ c.coordinates.symm) (τ z) :=
    ((contDiffOn_chartRead K hK c hc (τ z) hdom).contDiffAt
      (c.domain.isOpen.mem_nhds hdom)).differentiableAt (by simp)
  have hEq : (K ∘ ψ.symm) =ᶠ[𝓝 z] (K ∘ c.coordinates.symm) ∘ τ := by
    filter_upwards [hτn] with w hw
    have hw' : ψ.symm w ∈ c.chart.source := by
      rw [hτ, ModelWithCorners.extendCoordChange, PartialEquiv.trans_source] at hw
      simpa [hψ, extChartAt, OpenPartialHomeomorph.extend_source] using hw.2
    simp only [Function.comp_apply]
    change K (ψ.symm w) = K (c.coordinates.symm (c.coordinates (ψ.symm w)))
    rw [c.coordinates.left_inv (by simpa [OpenPartialHomeomorph.extend_source] using hw')]
  unfold chartDet
  rw [fderivWithin_of_mem_nhds hTn, hEq.fderiv_eq, fderiv_comp z hDK hDτ]
  simp only [ContinuousLinearMap.det]
  exact LinearMap.det_comp _ _

set_option maxHeartbeats 4000000 in
/-- **Premise P4.** -/
theorem phaseSign17 : PhaseSign17 := by
  intro M _ _ _ _ ι c hc hcover k k' hk hk' hImm' hRef hRef' hPref y q hq
  set ψ := extChartAt HS y with hψ
  set T := ψ.target with hT
  set F : E → ℝ := fun z => (fderivWithin ℝ (k' ∘ ψ.symm) T z).det with hF
  have hxS : ψ.symm q ∈ (chartAt H y).source := by
    have h := ψ.map_target hq
    rwa [hψ, extChartAt_source] at h
  obtain ⟨i, hi⟩ : ∃ i, ψ.symm q ∈ (c i).innerSource :=
    mem_iUnion.mp (hcover ▸ mem_univ (ψ.symm q))
  have hxi : ψ.symm q ∈ (c i).source := (c i).innerSource_subset_source hi
  -- continuity of `F` on `T`
  have hG' : ContDiffOn ℝ ∞ (k' ∘ ψ.symm) T :=
    (hk'.comp_contMDiffOn (contMDiffOn_extChartAt_symm y)).contDiffOn
  have hcont : ContinuousOn F T :=
    (ContinuousLinearMap.continuous_det).comp_continuousOn
      (hG'.continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target y) (by simp))
  -- `F q ≠ 0`
  have hne : F q ≠ 0 := by
    have h := prefRead_det_ne_zero k' hImm' (α := y) (x := ψ.symm q) hxS
    have hN := extChartAt_target_mem_nhdsWithin_of_mem (I := HS) hq
    have hU := (HS).uniqueDiffOn _ (extChartAt_target_subset_range y hq)
    have hD := (hG' q hq).differentiableWithinAt (by simp)
    simp only [prefRead] at h
    rw [show extChartAt HS y (ψ.symm q) = q from ψ.right_inv hq,
      fderivWithin_of_mem_nhdsWithin hN hU hD] at h
    exact h
  -- positivity at interior points of `T` near `q`
  have hpos : ∀ z ∈ T, 0 < z 0 → ψ.symm z ∈ (c i).source → 0 < F z := by
    intro z hz hz0 hzc
    obtain ⟨hdom, h1⟩ := prefDet_eq_chartDet_mul k hk (c i) (hc i) y hz hz0 hzc
    obtain ⟨-, h2⟩ := prefDet_eq_chartDet_mul k' hk' (c i) (hc i) y hz hz0 hzc
    have hk0 := hPref y z hz
    rw [h1] at hk0
    have hτ : 0 < (fderiv ℝ ((HS).extendCoordChange (chartAt H y) (c i).chart) z).det :=
      pos_of_mul_pos_right hk0 (hRef i _ hdom).le
    change 0 < (fderivWithin ℝ (k' ∘ ψ.symm) T z).det
    rw [h2]
    exact mul_pos (hRef' i _ hdom) hτ
  -- approach `q` along the inward normal
  let v : E := EuclideanSpace.single 0 1
  let path : ℝ → E := fun t => q + t • v
  have hpath0 : path 0 = q := by simp [path]
  have hpc : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have hrange : ∀ t, 0 ≤ t → path t ∈ range HS := by
    intro t ht
    have hq0 : 0 ≤ q 0 := by
      have h := extChartAt_target_subset_range (I := HS) y hq
      rw [range_modelWithCornersEuclideanHalfSpace] at h
      exact h
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ (q + t • v) 0
    simp [v]
    linarith
  have htend : Tendsto path (𝓝[>] 0) (𝓝[T] q) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h := (hpc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [hpath0] at h
    · have hN := extChartAt_target_mem_nhdsWithin_of_mem (I := HS) hq
      have hR : Tendsto path (𝓝[>] 0) (𝓝[range HS] q) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h := (hpc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          rwa [hpath0] at h
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact hrange t (le_of_lt ht)
      exact hR hN
  have hsrc : ψ.symm ⁻¹' (c i).source ∈ 𝓝[T] q := by
    have hcs : ContinuousWithinAt ψ.symm T q := continuousOn_extChartAt_symm y q hq
    exact hcs.preimage_mem_nhdsWithin ((c i).isOpen_source.mem_nhds hxi)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < F (path t) := by
    filter_upwards [htend (self_mem_nhdsWithin), htend hsrc, self_mem_nhdsWithin] with t hT' hs ht
    refine hpos (path t) hT' ?_ hs
    change 0 < (q + t • v) 0
    have hq0 : 0 ≤ q 0 := by
      have h := extChartAt_target_subset_range (I := HS) y hq
      rw [range_modelWithCornersEuclideanHalfSpace] at h
      exact h
    simp [v]
    have : (0 : ℝ) < t := ht
    linarith
  have hlim : Tendsto (F ∘ path) (𝓝[>] 0) (𝓝 (F q)) := (hcont q hq).tendsto.comp htend
  have hge : 0 ≤ F q := ge_of_tendsto hlim (hev.mono fun t ht => ht.le)
  exact lt_of_le_of_ne hge (Ne.symm hne)

end PLaplaceGenus.Decompose17

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option linter.unusedVariables false in
/-- Revised `theorem_1_7` (verbatim), conditional only on premises P2 (`InstanceInvariance17`) and P3 (`EndpointPremise17`); P4 is `Decompose17.phaseSign17`. -/
theorem theorem_1_7_of_endpoint_and_invariance
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ : M → ℝ) (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {κ : Type} [Fintype κ] (γ : κ → ℝ → M)
    (hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k))
    (hγperiodic : ∀ k t, γ k (t + 1) = γ k t)
    (hγboundary : ∀ k t, γ k t ∈ (𝓡∂ 2).boundary M)
    (hγinj : ∀ k k' t t', γ k t = γ k' t' → k = k' ∧ ∃ n : ℤ, t' = t + n)
    (hγcover : ∀ y ∈ (𝓡∂ 2).boundary M, ∃ k t, γ k t = y)
    (hγpositive : ∀ k t i, γ k t ∈ (c i).source →
      deriv (fun s => (c i).coordinates (γ k s) 1) t < 0)
    (dens : κ → ℝ → ℝ) (hdens : ∀ k, ContDiff ℝ ∞ (dens k))
    (hdensperiodic : ∀ k t, dens k (t + 1) = dens k t) (hdenspos : ∀ k t, 0 < dens k t)
    (h2 : Decompose17.InstanceInvariance17) (h3 : Decompose17.EndpointPremise17) :
    let A := toSobolevChartFamily c hc horient
    let V := SobolevChartFamily.compatibleSubmodule (p := p) A hpTop
    let T := surfaceBoundaryTraceL c hc horient hp hpTop
    let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
    let E := surfaceReducedEnergy hp hpTop c hc horient g₀ σ ρ hρ
    let bulk := surfaceBulk hpTop c hc horient g₀ σ ρ hρ
    let Smooth : (M → ℝ) → Prop := fun F => ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F
    let Represents : V → (M → ℝ) → Prop := fun z F =>
      ∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[A.chartMeasure i] F ∘ (c i).coordinates.symm
    let CurrentDensity : (M → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J =>
      (∀ k, Continuous (J k)) ∧ (∀ k t, J k (t + 1) = J k t) ∧
      ∃ zF : V, Represents zF F ∧ ∀ (K : M → ℝ) (zK : V), Smooth K → Represents zK K →
        fderiv ℝ E (T zF) (T zK) = ∑ k, ∫ t in (0 : ℝ)..1, K (γ k t) * J k t * dens k t
    let tangential : (M → ℝ) → κ → ℝ → ℝ := fun F k t => deriv (fun s => F (γ k s)) t / dens k t
    let Defined : (M → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J =>
      ∀ k t, (J k t, tangential F k t) ≠ (0, 0)
    let ArgumentLift : (M → ℝ) → (κ → ℝ → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J θ =>
      ∀ k, Continuous (θ k) ∧ ∀ t,
        (⟨J k t, tangential F k t⟩ : ℂ) =
          (‖(⟨J k t, tangential F k t⟩ : ℂ)‖ : ℂ) * Complex.exp ((θ k t : ℂ) * Complex.I)
    let wind : (κ → ℝ → ℝ) → ℝ := fun θ => ∑ k, (θ k 1 - θ k 0) / (2 * Real.pi)
    let Noncritical : (M → ℝ) → Prop := fun F =>
      ∃ (zF u : V) (U : M → ℝ), Represents zF F ∧ T u = T zF ∧
        (∀ w : V, T w = T zF → bulk u ≤ bulk w) ∧
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 U ∧ (∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) U x ≠ 0) ∧
        Represents u U
    ∃ hCW : FiniteCWType M,
    let χ : ℤ := @eulerChar M _ hCW
    (∀ F, Smooth F → ∃! J, CurrentDensity F J) ∧
    (∃ F J θ, Smooth F ∧ CurrentDensity F J ∧ Defined F J ∧ ArgumentLift F J θ ∧
      wind θ = -χ) ∧
    (∀ F J θ, Smooth F → CurrentDensity F J → Defined F J → ArgumentLift F J θ →
      wind θ ≤ -χ ∧ (wind θ = -χ ↔ Noncritical F)) ∧
    (∀ F J, Smooth F → CurrentDensity F J → Noncritical F → Defined F J) ∧
    ∀ e : ConnectedComponents ((𝓡∂ 2).boundary M) → C(Circle, (𝓡∂ 2).boundary M),
      (∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i)) → (∀ i, Injective (e i)) →
      Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) → (⋃ i, range (e i)) = univ →
      -χ = 2 * (surfaceGenus (BoundaryCappedSpace SurfaceExtension.capBoundaryInclusion e) : ℤ) +
        Fintype.card κ - 2 := by
  exact theorem_1_7_of_coOrientedClauses c hc horient hcover root hroot hbd hp hpTop g σ hσ hσpos
    ρ hρ γ hγ hγperiodic hγboundary hγinj hγcover hγpositive dens hdens hdensperiodic hdenspos
    (Decompose17.coOrientedClauses17_of_premises h2 h3 Decompose17.phaseSign17 c hc horient hcover hbd hp hpTop g σ hσ
      hσpos γ hγ hγperiodic hγboundary hγinj hγcover hγpositive dens hdens hdensperiodic hdenspos)

end PLaplaceGenus

#print axioms PLaplaceGenus.Decompose17.prefDet_eq_chartDet_mul
#print axioms PLaplaceGenus.Decompose17.phaseSign17
#print axioms PLaplaceGenus.theorem_1_7_of_endpoint_and_invariance
