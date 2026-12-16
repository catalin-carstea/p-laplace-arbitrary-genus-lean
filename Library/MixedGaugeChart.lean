import MixedGaugeChartAlgebra
import MixedGaugeForward

/-!
# Theorem 11.5 (`th:mixedrecovery`): one gauge object for both directions

The forward assembly (`MixedGaugeForward.lean`) produces `Φ` with the gauge identity in chart form,
`MetricPullbackInCharts c Φ (σ₁^{2/(2-r)} g₁) (σ₂^{2/(2-r)} g₂)`, whereas the transport lemma
`exists_surfaceMixedReducedEnergy_transport_of_gauge` consumes an intrinsic isometry
(`PreservesIntrinsicMetric`, at every point including the boundary). This file removes the
mismatch for intrinsic metrics `g_k = G_k`: the chart form of the gauge already gives, on every
chart domain, the coefficient identity needed for the integrands (`mg_effectiveScale_of_chartGauge`),
so the converse is proved from the chart form directly
(`surfaceMixedReducedEnergy_eq_of_chartGauge`); its positive Jacobians also orient the combined
atlas `c ⊔ Φ^* c` (`mg_pulledAtlas_orientation`).

`theorem_11_5_mixedRecovery` then states Theorem 11.5 as an equivalence for intrinsic metrics, with
the same gauge object on both sides. **The forward implication is conditional** on the open
premises `MixedQuadraticLinearDNPremise` and `PDNEffectiveMetricRecoveryPremise`; the converse is
unconditional. The atlas hypothesis `hsat` (pullbacks of the chosen charts by diffeomorphisms lie
in `atlas`) holds for the saturated structure `surfaceMaximalChartedSpace`.
-/

open Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

theorem mg_energyDensity_two_eq_of_rescaled_eq {G H : Mat₂} (hG : G.PosDef) (hH : H.PosDef)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s • G = t • H) (ξ : Covector) :
    energyDensity 2 G ξ = energyDensity 2 H ξ := by
  have hs' : energyDensity 2 (s • G) ξ = energyDensity 2 G ξ := by
    rw [energyDensity_smul hs hG]
    norm_num
  have ht' : energyDensity 2 (t • H) ξ = energyDensity 2 H ξ := by
    rw [energyDensity_smul ht hH]
    norm_num
  exact hs'.symm.trans ((congrArg (fun C => energyDensity 2 C ξ) h).trans ht')

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

omit [Fintype ι] in
set_option backward.isDefEq.respectTransparency false in
/-- **Chart gauge ⇒ coefficient identity on chart domains.** If
`Φ^* (σ₂^{2/(2-r)} G₂) = σ₁^{2/(2-r)} G₁` holds in chart form for the chart readings of intrinsic
metrics, then on every chart domain the effective coefficient of `G₂` in `c i` equals that of `G₁`
in the pulled-back chart `Φ^* c_i`. -/
theorem mg_effectiveScale_of_chartGauge (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hC : ∀ a, (Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph) a).chart ∈
      atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (G₁ G₂ : IntrinsicMetric M) {r : ℝ} (σ₁ σ₂ : M → ℝ) (hσ₁ : Continuous σ₁)
    (hσ₂ : Continuous σ₂) (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (hpull : MetricPullbackInCharts c Φ
      ((SurfaceMetricInCharts.ofIntrinsic c (fun i => hC (Sum.inl i)) G₁).effectiveMetric
        r σ₁ hσ₁ hσ₁pos)
      ((SurfaceMetricInCharts.ofIntrinsic c (fun i => hC (Sum.inl i)) G₂).effectiveMetric
        r σ₂ hσ₂ hσ₂pos))
    (i : ι) {x : ChartPlane} (hx : x ∈ (c i).domain) :
    σ₂ ((c i).coordinates.symm x) ^ (2 / (2 - r)) • intrinsicChartPlaneMetric G₂ (c i) x =
      σ₁ (((c i).pullbackChart Φ.toHomeomorph).coordinates.symm x) ^ (2 / (2 - r)) •
        intrinsicChartPlaneMetric G₁ ((c i).pullbackChart Φ.toHomeomorph) x := by
  let C := Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph)
  let H₁ := (SurfaceMetricInCharts.ofIntrinsic C hC G₁).effectiveMetric r σ₁ hσ₁ hσ₁pos
  let H₂ := (SurfaceMetricInCharts.ofIntrinsic C hC G₂).effectiveMetric r σ₂ hσ₂ hσ₂pos
  have hx' : x ∈ ((c i).domain : Set ChartPlane) := hx
  rw [← (c i).coordinates_image_source_interior (hC (Sum.inl i))] at hx'
  obtain ⟨y, ⟨hys, hyint⟩, rfl⟩ := hx'
  set y' := Φ.symm y with hy'
  have hΦy' : Φ y' = y := Φ.apply_symm_apply y
  have hy'int : y' ∈ (𝓡∂ 2).interior M := mg_map_interior Φ.symm hyint
  have hy'd : y' ∈ (C (Sum.inr i)).source := by
    change y' ∈ ((c i).pullbackChart Φ.toHomeomorph).source
    rw [pullbackChart_source]
    change Φ y' ∈ (c i).source
    rw [hΦy']; exact hys
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover ▸ mem_univ y' : y' ∈ ⋃ k, (c k).innerSource)
  have hk' : y' ∈ (C (Sum.inl k)).source := (c k).innerSource_subset_source hk
  have hb : Φ y' ∈ (C (Sum.inl i)).source := by rw [hΦy']; exact hys
  have h0 := (hpull k i y' hk' hb hy'int).2
  have h1 := mg_metricPullback_change hC H₁ H₂ Φ (a := Sum.inl k) (a' := Sum.inr i)
    (b := Sum.inl i) (b' := Sum.inl i) hk' hy'd hb hb hy'int h0
  have hJ : surfaceMapJacobian C Φ (Sum.inr i) (Sum.inl i) y' = 1 :=
    mg_pulledJacobian_eq_one Φ c hC ((c i).source_subset hb) (hΦy' ▸ hyint)
  rw [hJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h1
  have hcoord : (C (Sum.inr i)).coordinates y' = (c i).coordinates y := by
    change (c i).coordinates (Φ y') = _
    rw [hΦy']
  rw [hcoord] at h1
  have hcoord2 : (C (Sum.inl i)).coordinates (Φ y') = (c i).coordinates y := by
    change (c i).coordinates (Φ y') = _
    rw [hΦy']
  rw [hcoord2] at h1
  exact h1

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 190000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Theorem 11.5, converse from the chart gauge (energies).** For intrinsic metrics `G₁, G₂`,
a smooth boundary-fixing `Φ` with `α₂ ∘ Φ = α₁` and the chart identity
`Φ^* (σ₂^{2/(2-r)} G₂) = σ₁^{2/(2-r)} G₁` (`r ≠ 2`) gives equal mixed reduced energies on the full
trace space `X_q(c)`, `q = max(2, r)`, for the same atlas and partition. -/
theorem surfaceMixedReducedEnergy_eq_of_chartGauge [CompactSpace M]
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (c d : ι → RelativelyCompactSurfaceChart M)
    (hdc : d = fun i => (c i).pullbackChart Φ.toHomeomorph)
    (hC : ∀ i, (Sum.elim c d i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horientC : ∀ i j, ∀ x ∈ ((Sum.elim c d i).coordinateChange (Sum.elim c d j)).source,
      0 < (fderivWithin ℝ ((Sum.elim c d i).coordinateChange (Sum.elim c d j))
        ((Sum.elim c d i).coordinateChange (Sum.elim c d j)).source x).det)
    (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hpq : p ≤ q)
    {r : ℝ} (hr : r ≠ 2) (hpType : p.toReal = 2 ∨ p.toReal = r)
    (hqType : q.toReal = 2 ∨ q.toReal = r)
    (G₁ G₂ : IntrinsicMetric M) (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : Continuous α₁) (hα₁pos : ∀ x, 0 < α₁ x)
    (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (hα : ∀ x, α₂ (Φ x) = α₁ x)
    (hpull : MetricPullbackInCharts c Φ
      ((SurfaceMetricInCharts.ofIntrinsic c (fun i => hC (Sum.inl i)) G₁).effectiveMetric
        r σ₁ hσ₁ hσ₁pos)
      ((SurfaceMetricInCharts.ofIntrinsic c (fun i => hC (Sum.inl i)) G₂).effectiveMetric
        r σ₂ hσ₂ hσ₂pos))
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    surfaceMixedReducedEnergy hpTop hq hqTop hpq c (fun i => hC (Sum.inl i))
        (fun i j => horientC (Sum.inl i) (Sum.inl j))
        (SurfaceMetricInCharts.ofIntrinsic c (fun i => hC (Sum.inl i)) G₁)
        (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ =
      surfaceMixedReducedEnergy hpTop hq hqTop hpq c (fun i => hC (Sum.inl i))
        (fun i j => horientC (Sum.inl i) (Sum.inl j))
        (SurfaceMetricInCharts.ofIntrinsic c (fun i => hC (Sum.inl i)) G₂)
        (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ := by
  subst hdc
  let hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M := fun i => hC (Sum.inl i)
  let hd : ∀ i, ((c i).pullbackChart Φ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M :=
    fun i => hC (Sum.inr i)
  let G := SurfaceMetricInCharts.ofIntrinsic c hc G₂
  let H := SurfaceMetricInCharts.ofIntrinsic (fun i => (c i).pullbackChart Φ.toHomeomorph) hd G₁
  have hmatch (s : ℝ) (hs : s = 2 ∨ s = r) (i : ι) (x : ChartPlane) (hx : x ∈ (c i).domain)
      (ξ : Covector) :
      mixedWeight α₂ σ₂ s ((c i).coordinates.symm x) * energyDensity s (G.coeff i x) ξ =
        mixedWeight α₁ σ₁ s (((c i).pullbackChart Φ.toHomeomorph).coordinates.symm x) *
          energyDensity s (H.coeff i x) ξ := by
    let y := (c i).coordinates.symm x
    let y' := ((c i).pullbackChart Φ.toHomeomorph).coordinates.symm x
    have hy : Φ y' = y := Φ.toHomeomorph.apply_symm_apply y
    have hG := G.posDef i x ((c i).domain_subset_coordinateClosure (hc i) hx)
    have hH := H.posDef i x (((c i).pullbackChart Φ.toHomeomorph).domain_subset_coordinateClosure
      (hd i) hx)
    have hScale : σ₂ y ^ (2 / (2 - r)) • G.coeff i x = σ₁ y' ^ (2 / (2 - r)) • H.coeff i x :=
      mg_effectiveScale_of_chartGauge Φ c hC hcover G₁ G₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos hpull i hx
    rcases hs with hs | hs
    · have ha : α₁ y' = α₂ y := by rw [← hα y', hy]
      rw [mixedWeight_of_eq_two hs, mixedWeight_of_eq_two hs, hs, ha,
        mg_energyDensity_two_eq_of_rescaled_eq hG hH (Real.rpow_pos_of_pos (hσ₂pos _) _)
          (Real.rpow_pos_of_pos (hσ₁pos _) _) hScale]
    · have he := congrArg (fun A => energyDensity r A ξ) hScale
      rw [energyDensity_effectiveMetric hr (hσ₂pos y) hG,
        energyDensity_effectiveMetric hr (hσ₁pos y') hH] at he
      rw [mixedWeight_of_ne_two (hs ▸ hr), mixedWeight_of_ne_two (hs ▸ hr), hs]
      exact he
  obtain ⟨D, hDtrace, hDenergy⟩ := exists_surfaceMixedReducedEnergy_transport_of_integrands Φ c hc
    hd (fun i j => horientC (Sum.inl i) (Sum.inl j)) (fun i j => horientC (Sum.inr i) (Sum.inr j))
    hpTop hq hqTop hpq hcover G H (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal)
    (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ (hmatch _ hpType)
    (hmatch _ hqType)
  obtain ⟨-, A, hB, hcommon⟩ := mixedGauge_boundaryIdentification Φ c _ rfl hC horientC hfix hcover
    hq hqTop D hDtrace
  let ρ' := ρ.pullbackSurface Φ
  have hρ' : ρ'.IsSubordinate (fun i => ((c i).pullbackChart Φ.toHomeomorph).source) := by
    simpa only [pullbackChart_source, Diffeomorph.coe_toHomeomorph] using
      ρ.pullbackSurface_isSubordinate Φ hρ
  have hα₁' : ∀ s, Continuous (mixedWeight α₁ σ₁ s) := mixedWeight_continuous hα₁ hσ₁
  have hα₁nn : ∀ s x, 0 ≤ mixedWeight α₁ σ₁ s x := fun s x =>
    (mixedWeight_pos hα₁pos hσ₁pos s x).le
  have hatlas := mg_surfaceMixedReducedEnergy_eq_of_coverEquiv (Sum.elim c _) hC horientC
    hp hpTop hq hqTop hpq (SurfaceMetricInCharts.ofIntrinsic (Sum.elim c _) hC G₁)
    (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) (hα₁' _) (hα₁' _)
    (hα₁nn _) (hα₁nn _) ρ ρ' hρ hρ' A D hB hcommon
  funext f
  exact (hatlas f).symm.trans (hDenergy f)

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 190000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Theorem 11.5 (`th:mixedrecovery`) for intrinsic metrics; forward direction conditional.**
Let `M` be a compact connected bordered surface with nonempty boundary, `c` a finite oriented
atlas whose pullbacks by diffeomorphisms remain in `atlas` (`hsat`; true for the saturated
structure), `p < q` the exponents `2` and `r ≠ 2` in some order (`q = max(2, r)`; both `r < 2`
and `r > 2`), and `(G_k, α_k, σ_k)` smooth data. Then equality of the mixed boundary maps on
smooth traces for every subordinate partition is equivalent to the existence of a single smooth
boundary-fixing `Φ` with `α₂ ∘ Φ = α₁` and `Φ^* (σ₂^{2/(2-r)} G₂) = σ₁^{2/(2-r)} G₁` (chart form,
positive Jacobians).

The implication `→` uses the open premises `quadPremise` and `nonlinPremiseP/Q`; `←` is
unconditional. -/
theorem theorem_11_5_mixedRecovery [CompactSpace M] [ConnectedSpace M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hsat : ∀ (Ψ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) i,
      ((c i).pullbackChart Ψ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hlt : p < q)
    {r : ℝ} (hr : r ≠ 2) (hpType : p.toReal = 2 ∨ p.toReal = r)
    (hqType : q.toReal = 2 ∨ q.toReal = r)
    (quadPremise : MixedQuadraticLinearDNPremise hc horient)
    (nonlinPremiseP : PDNEffectiveMetricRecoveryPremise hc horient hp hpTop)
    (nonlinPremiseQ : PDNEffectiveMetricRecoveryPremise hc horient hq hqTop)
    (G₁ G₂ : IntrinsicMetric M) (hG₁ : (SurfaceMetricInCharts.ofIntrinsic c hc G₁).IsSmooth)
    (hG₂ : (SurfaceMetricInCharts.ofIntrinsic c hc G₂).IsSmooth)
    (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₁) (hα₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₂)
    (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hα₁pos : ∀ x, 0 < α₁ x) (hα₂pos : ∀ x, 0 < α₂ x)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x) :
    (∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
      (hρ : ρ.IsSubordinate (fun i => (c i).source)),
      ∀ f ∈ smoothSurfaceTraceSubmodule c hc horient hqTop hq,
      ∀ k ∈ smoothSurfaceTraceSubmodule c hc horient hqTop hq,
        fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient
          (SurfaceMetricInCharts.ofIntrinsic c hc G₁)
          (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ) f k =
        fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient
          (SurfaceMetricInCharts.ofIntrinsic c hc G₂)
          (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ) f k) ↔
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      (∀ x, α₂ (Φ x) = α₁ x) ∧
      MetricPullbackInCharts c Φ
        ((SurfaceMetricInCharts.ofIntrinsic c hc G₁).effectiveMetric r σ₁ hσ₁.continuous hσ₁pos)
        ((SurfaceMetricInCharts.ofIntrinsic c hc G₂).effectiveMetric r σ₂ hσ₂.continuous
          hσ₂pos) := by
  constructor
  · intro hmix
    exact mixed_common_map_of_sameMixedDN hc horient hcover root hroot hbd hp hpTop hq hqTop hlt
      hr hpType hqType quadPremise nonlinPremiseP nonlinPremiseQ _ _ hG₁ hG₂ α₁ α₂ σ₁ σ₂ hα₁ hα₂
      hσ₁ hσ₂ hα₁pos hα₂pos hσ₁pos hσ₂pos hmix
  · rintro ⟨Φ, hfix, hα, hpull⟩ ρ hρ f _ k _
    have hC : ∀ a, (Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph) a).chart ∈
        atlas (EuclideanHalfSpace 2) M := by
      intro a
      cases a with
      | inl i => exact hc i
      | inr i => exact hsat Φ i
    have horientC := mg_pulledAtlas_orientation hc horient Φ hcover
      (fun i j x hx hj hint => (hpull i j x hx hj hint).1)
    have hE := surfaceMixedReducedEnergy_eq_of_chartGauge Φ c _ rfl hC horientC hfix hcover hp
      hpTop hq hqTop hlt.le hr hpType hqType G₁ G₂ α₁ α₂ σ₁ σ₂ hα₁.continuous hα₁pos
      hσ₁.continuous hσ₂.continuous hσ₁pos hσ₂pos hα hpull ρ hρ
    exact congrArg (fun E => fderiv ℝ E f k) hE

end PLaplaceGenus

#print axioms PLaplaceGenus.mg_energyDensity_two_eq_of_rescaled_eq
#print axioms PLaplaceGenus.mg_effectiveScale_of_chartGauge
#print axioms PLaplaceGenus.surfaceMixedReducedEnergy_eq_of_chartGauge
#print axioms PLaplaceGenus.theorem_11_5_mixedRecovery
