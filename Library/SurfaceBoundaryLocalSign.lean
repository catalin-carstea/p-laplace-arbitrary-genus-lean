import SurfaceBoundaryTangentialTrace

open Filter Function Set MeasureTheory TopologicalSpace Matrix TauCeti Metric
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

section

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

section

variable [CompactSpace M] [PreconnectedSpace M]

include hc horient hp in
set_option maxHeartbeats 5600000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- The boundary sign homotopy only uses the actual covector readings
on one closed chart rectangle and the local common tangential derivative. -/
theorem surfaceBoundaryNoncritical_homotopy_of_symmetricResponses_local
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g₀ g₁ : SurfaceMetricInCharts c) (σ₀ σ₁ : M → ℝ)
    (hσ₀ : Continuous σ₀) (hσ₁ : Continuous σ₁)
    (hσ₀P : ∀ x, 0 < σ₀ x) (hσ₁P : ∀ x, 0 < σ₁ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₀ u₁ : V) (hbase : T u₀ = T u₁)
    (hbaseSmooth : T u₀ ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp)
    (hweak₀ : let part := surfaceWeightedPartition c hc horient g₀ σ₀ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₀.val w.val = 0)
    (hweak₁ : let part := surfaceWeightedPartition c hc horient g₁ σ₁ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₁.val w.val = 0)
    (hS : let E₀ := surfaceReducedEnergy hp hpTop c hc horient g₀ σ₀ ρ hρ
      let E₁ := surfaceReducedEnergy hp hpTop c hc horient g₁ σ₁ ρ hρ
      ∀ k ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp, ∃ Q : ℝ,
        Tendsto (symmetricSecondQuotient E₀ (T u₀) k) (𝓝[≠] 0) (𝓝 Q) ∧
        Tendsto (symmetricSecondQuotient E₁ (T u₀) k) (𝓝[≠] 0) (𝓝 Q))
    (j : ι) (r : SurfaceBoundaryRectangle (c j))
    (v₀ v₁ : ChartPlane → Covector)
    (hv₀ : ∀ᵐ q ∂(a).chartMeasure j, chartProductCoordinates q ∈ r.closedPositive →
      WithLp.ofLp (W1p.gradient (u₀.val j) q) = v₀ q)
    (hv₁ : ∀ᵐ q ∂(a).chartMeasure j, chartProductCoordinates q ∈ r.closedPositive →
      WithLp.ofLp (W1p.gradient (u₁.val j) q) = v₁ q)
    (hvc₀ : ContinuousOn v₀ (chartProductCoordinates ⁻¹' r.closedPositive))
    (hvc₁ : ContinuousOn v₁ (chartProductCoordinates ⁻¹' r.closedPositive))
    (b : ℝ → ℝ)
    (hT₀ : ∀ y ∈ r.face, HasDerivAt b (v₀ (chartProductCoordinates.symm (0,y)) 1) y)
    (hT₁ : ∀ y ∈ r.face, HasDerivAt b (v₁ (chartProductCoordinates.symm (0,y)) 1) y)
    (hNC : ∀ y ∈ r.face, v₀ (chartProductCoordinates.symm (0, y)) ≠ 0) :
    ∀ y ∈ r.face, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • v₀ (chartProductCoordinates.symm (0, y)) +
        t • v₁ (chartProductCoordinates.symm (0, y)) ≠ 0 := by
  classical
  let E₀ := surfaceReducedEnergy hp hpTop c hc horient g₀ σ₀ ρ hρ
  let E₁ := surfaceReducedEnergy hp hpTop c hc horient g₁ σ₁ ρ hρ
  let Λ := fderiv ℝ E₀ (T u₀)
  let part₀ := surfaceWeightedPartition c hc horient g₀ σ₀ ρ hρ
  let part₁ := surfaceWeightedPartition c hc horient g₁ σ₁ ρ hρ
  have hEq : Λ = fderiv ℝ E₁ (T u₁) := by
    rw [← hbase]
    exact surface_current_eq_of_symmetricSecondResponses hp hpTop c hc horient hinner root hroot
      g₀ g₁ σ₀ σ₁ hσ₀ hσ₀P hσ₁ hσ₁P ρ hρ (T u₀) hbaseSmooth hS
  have hΛ₀ (w : V) : Λ (T w) = (a).metricFluxIntegral part₀.metric part₀.weighted u₀.val w.val :=
    surfaceReducedEnergy_fderiv_eq_flux_of_weak hp hpTop c hc horient hinner root hroot
      g₀ σ₀ hσ₀ hσ₀P ρ hρ u₀ w hweak₀
  have hΛ₁ (w : V) : Λ (T w) = (a).metricFluxIntegral part₁.metric part₁.weighted u₁.val w.val := by
    rw [hEq]
    exact surfaceReducedEnergy_fderiv_eq_flux_of_weak hp hpTop c hc horient hinner root hroot
      g₁ σ₁ hσ₁ hσ₁P ρ hρ u₁ w hweak₁
  let Q : Set ChartPlane := chartProductCoordinates ⁻¹' r.closedPositive
  let patch := fun (u : V) (v : ChartPlane → Covector) q =>
    if q ∈ Q then v q else WithLp.ofLp (W1p.gradient (u.val j) q)
  have hpatch (u : V) (v : ChartPlane → Covector)
      (hv : ∀ᵐ q ∂(a).chartMeasure j, q ∈ Q → WithLp.ofLp (W1p.gradient (u.val j) q) = v q) :
      ∀ᵐ q ∂(a).chartMeasure j, WithLp.ofLp (W1p.gradient (u.val j) q) = patch u v q := by
    filter_upwards [hv] with q hq
    by_cases h : q ∈ Q
    · simpa only [patch, ite_eq_left h] using hq h
    · simp only [patch, ite_eq_right h]
  have hcont (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
      (u : V) (v : ChartPlane → Covector) (hv : ContinuousOn v Q) :
      ContinuousOn (surfaceChartFluxVector p.toReal g σ j (patch u v)) r.closedPositive := by
    let k := chartProductCoordinates.symm
    have hk : MapsTo k r.closedPositive (c j).coordinateClosure := r.inverse_maps_closedPositive_coordinateClosure
    have hkQ : MapsTo k r.closedPositive Q := fun z hz => by
      simpa only [Q, Set.mem_preimage, k, ContinuousLinearEquiv.apply_symm_apply] using hz
    have hQ : Q ⊆ (c j).coordinateClosure := fun q hq => by
      simpa only [k, ContinuousLinearEquiv.symm_apply_apply] using hk hq
    have hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
    have hf : ContinuousOn (fun q => fluxVector p.toReal (g.coeff j q) (v q)) Q :=
      continuousOn_fluxVector_of_gt_one hpR ((g.continuousOn j).mono hQ) hv (fun q hq => g.posDef j q (hQ hq))
    have hj := hf.comp k.continuous.continuousOn hkQ
    have hs := (hσ.comp_continuousOn (c j).continuousOn_coordinateClosure_inverse).comp
      k.continuous.continuousOn hk
    have hJ := (hs.mul ((continuous_apply (0 : Fin 2)).comp_continuousOn hj)).prodMk
      (hs.mul ((continuous_apply (1 : Fin 2)).comp_continuousOn hj))
    refine hJ.congr fun z hz => ?_
    have hzp : chartProductCoordinates.symm z ∈ Q := hkQ hz
    have he : patch u v (chartProductCoordinates.symm z) = v (chartProductCoordinates.symm z) :=
      ite_eq_left hzp
    simp only [surfaceChartFluxVector, he]
    rfl
  have hN := surfaceBoundaryCurrent_eq_normalComponent_of_agree_on_rectangle hc horient hp hpTop
    g₀ g₁ σ₀ σ₁ hσ₀ hσ₁ (fun x => (hσ₀P x).le) (fun x => (hσ₁P x).le)
    ρ ρ hρ hρ u₀ u₁ Λ Λ hΛ₀ hΛ₁ j r (patch u₀ v₀) (patch u₁ v₁)
    (hpatch u₀ v₀ hv₀) (hpatch u₁ v₁ hv₁)
    (hcont g₀ σ₀ hσ₀ u₀ v₀ hvc₀) (hcont g₁ σ₁ hσ₁ u₁ v₁ hvc₁)
    (fun _ _ _ _ _ => rfl)
  intro y hy t ht
  let q := chartProductCoordinates.symm (0,y)
  have hy' : (0,y) ∈ r.closedPositive := ⟨⟨le_rfl, r.R_pos.le⟩, Ioo_subset_Icc_self hy⟩
  have hq : q ∈ (c j).coordinateClosure := r.inverse_maps_closedPositive_coordinateClosure hy'
  have hqQ : q ∈ Q := by
    simpa only [q, Q, Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hy'
  have hNeq : σ₀ ((c j).coordinates.symm q) * fluxVector p.toReal (g₀.coeff j q) (v₀ q) 0 =
      σ₁ ((c j).coordinates.symm q) * fluxVector p.toReal (g₁.coeff j q) (v₁ q) 0 := by
    simpa only [surfaceChartFluxVector, q, patch, ite_eq_left hqQ] using neg_injective (hN y hy)
  exact covector_boundary_homotopy_ne_zero_of_flux_eq p.toReal (g₀.posDef j q hq) (g₁.posDef j q hq)
    (hσ₀P _) (hσ₁P _) (hNC y hy) ((hT₀ y hy).unique (hT₁ y hy)) hNeq ht.1 ht.2

end

end

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceBoundaryNoncritical_homotopy_of_symmetricResponses_local
