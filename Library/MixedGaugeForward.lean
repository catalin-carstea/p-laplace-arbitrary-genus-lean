import MixedGaugeConverse
import MixedCommonMap
import SurfaceMixedRecovery

/-!
# Theorem 11.5 (`th:mixedrecovery`): forward geometric assembly (conditional)

From equal mixed boundary maps on smooth traces (`eq:mix`, every subordinate partition), the
pure boundary maps agree at both exponents on the full trace spaces
(`surface_pure_current_eq_of_mixedCurrent_eq_on_smooth`, proved; this is `lem:mix` plus density).
Then:

* at exponent `2`, Theorem A.1 (`theorem_A1_inverse_unconditional`, proved) gives `Φ₂` pulling
  `α₂ g₂⁻¹ dV_{g₂}` back to `α₁ g₁⁻¹ dV_{g₁}`, **provided** the pure quadratic response is
  identified with the weak linear DN map of the density `α g⁻¹ dV_g`
  (`MixedQuadraticLinearDNPremise`, an open premise);
* at exponent `r ≠ 2`, the nonlinear inverse result (`PDNEffectiveMetricRecoveryPremise`, an open
  premise from `WeightRecoveryEffective.lean`) gives `Φ_r` with
  `Φ_r^* (σ₂^{2/(2-r)} g₂) = σ₁^{2/(2-r)} g₁`;
* `mixed_common_map` (proved) shows `Φ₂ = Φ_r`, giving one map satisfying `eq:mixgauge`.

**This assembly is conditional** on the two named premises; it is not an unconditional proof
of the forward direction of Theorem 11.5.

* `MixedQuadraticLinearDNPremise` : open premise (pure quadratic response ↦ weak linear DN map).
* `pdnEffectiveMetricRecoveryPremise_of_toReal_eq_two` : the nonlinear premise is vacuous at
  exponent `2`, so it may be required at both mixed exponents.
* `sameSurfacePDN_of_sameMixedDN` : equal mixed maps give equal pure maps (proved).
* `mixed_common_map_of_samePureDN` : conditional common map from equal pure maps.
* `mixed_common_map_of_sameMixedDN` : conditional common map from equal mixed maps.
-/

open Set Filter TopologicalSpace TauCeti
open scoped ENNReal Manifold ContDiff Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] in
theorem mixedWeight_of_eq_two {α σ : M → ℝ} {s : ℝ} (hs : s = 2) : mixedWeight α σ s = α := by
  unfold mixedWeight; simp [hs]

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] in
theorem mixedWeight_of_ne_two {α σ : M → ℝ} {s : ℝ} (hs : s ≠ 2) : mixedWeight α σ s = σ := by
  unfold mixedWeight; simp [hs]

/-- **Open premise (pure quadratic response ↦ weak linear DN map; owned elsewhere).** At an
exponent `e` with `e.toReal = 2`, equal derivatives of the reduced quadratic energies of
`(g₁, α₁)` and `(g₂, α₂)` (`SameSurfacePDN`, i.e. equal `Λ_{2,α,g}`) give equal weak linear
DN maps of the conductivity densities `α_k g_k⁻¹ dV_{g_k}` (`SameWeakLinearDN`), the hypothesis
of Theorem A.1. -/
def MixedQuadraticLinearDNPremise
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det) : Prop :=
  ∀ (e : ℝ≥0∞) [Fact (1 ≤ e)] (he : 1 < e) (heTop : e ≠ ⊤), e.toReal = 2 →
  ∀ (g₁ g₂ : SurfaceMetricInCharts c), g₁.IsSmooth → g₂.IsSmooth →
  ∀ (α₁ α₂ : M → ℝ) (hα₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₁) (hα₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₂)
    (hα₁pos : ∀ x, 0 < α₁ x) (hα₂pos : ∀ x, 0 < α₂ x),
    SameSurfacePDN hc horient he heTop g₁ α₁ g₂ α₂ →
    SameWeakLinearDN hc horient
      (SurfaceConductivityDensity.ofQuadraticMetric hc horient g₁ α₁ hα₁.continuous hα₁pos)
      (SurfaceConductivityDensity.ofQuadraticMetric hc horient g₂ α₂ hα₂.continuous hα₂pos)

/-- The nonlinear recovery premise is vacuous at an exponent equal to `2`. -/
theorem pdnEffectiveMetricRecoveryPremise_of_toReal_eq_two [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {e : ℝ≥0∞} [Fact (1 ≤ e)] (he : 1 < e) (heTop : e ≠ ⊤) (h2 : e.toReal = 2) :
    PDNEffectiveMetricRecoveryPremise hc horient he heTop :=
  fun hne => absurd h2 hne

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 190000 in
/-- Equal mixed boundary maps on smooth traces, for every subordinate partition, give equal
pure boundary maps at both exponents (`lem:mix` with continuity and density; proved). -/
theorem sameSurfacePDN_of_sameMixedDN [CompactSpace M] [PreconnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hlt : p < q)
    (g₁ g₂ : SurfaceMetricInCharts c) (σp₁ σq₁ σp₂ σq₂ : M → ℝ)
    (hσp₁ : Continuous σp₁) (hσq₁ : Continuous σq₁)
    (hσp₂ : Continuous σp₂) (hσq₂ : Continuous σq₂)
    (hposp₁ : ∀ x, 0 < σp₁ x) (hposq₁ : ∀ x, 0 < σq₁ x)
    (hposp₂ : ∀ x, 0 < σp₂ x) (hposq₂ : ∀ x, 0 < σq₂ x)
    (hmix : ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
      (hρ : ρ.IsSubordinate (fun i => (c i).source)),
      ∀ f ∈ smoothSurfaceTraceSubmodule c hc horient hqTop hq,
      ∀ k ∈ smoothSurfaceTraceSubmodule c hc horient hqTop hq,
        fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient g₁ σp₁ σq₁ ρ hρ) f k =
          fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient g₂ σp₂ σq₂ ρ hρ) f k) :
    SameSurfacePDN hc horient hp hpTop g₁ σp₁ g₂ σp₂ ∧
      SameSurfacePDN hc horient hq hqTop g₁ σq₁ g₂ σq₂ := by
  refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · exact (surface_pure_current_eq_of_mixedCurrent_eq_on_smooth hp hpTop hq hqTop hlt.le c hc
      horient hcover root hroot hlt g₁ g₂ σp₁ σq₁ σp₂ σq₂ hσp₁ hσq₁ hσp₂ hσq₂ hposp₁ hposq₁
      hposp₂ hposq₂ ρ hρ (hmix ρ hρ)).1
  · exact (surface_pure_current_eq_of_mixedCurrent_eq_on_smooth hp hpTop hq hqTop hlt.le c hc
      horient hcover root hroot hlt g₁ g₂ σp₁ σq₁ σp₂ σq₂ hσp₁ hσq₁ hσp₂ hσq₂ hposp₁ hposq₁
      hposp₂ hposq₂ ρ hρ (hmix ρ hρ)).2

/-- **Conditional common map from equal pure maps.** Equal pure quadratic maps of
`(g_k, α_k)` (exponent `e₂`, `e₂.toReal = 2`) and equal pure `r`-maps of `(g_k, σ_k)`
(exponent `e_r`, `e_r.toReal ≠ 2`) give, under the two named open premises, one smooth
boundary-fixing `Φ` with `α₂ ∘ Φ = α₁` and `Φ^* (σ₂^{2/(2-r)} g₂) = σ₁^{2/(2-r)} g₁`
(and `Φ^* (α₂ g₂⁻¹ dV_{g₂}) = α₁ g₁⁻¹ dV_{g₁}`). -/
theorem mixed_common_map_of_samePureDN [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (quadPremise : MixedQuadraticLinearDNPremise hc horient)
    {e₂ eᵣ : ℝ≥0∞} [Fact (1 ≤ e₂)] [Fact (1 ≤ eᵣ)] (he₂ : 1 < e₂) (he₂Top : e₂ ≠ ⊤)
    (heᵣ : 1 < eᵣ) (heᵣTop : eᵣ ≠ ⊤) (h₂ : e₂.toReal = 2) (hᵣ : eᵣ.toReal ≠ 2)
    (nonlinPremise : PDNEffectiveMetricRecoveryPremise hc horient heᵣ heᵣTop)
    (g₁ g₂ : SurfaceMetricInCharts c) (hg₁ : g₁.IsSmooth) (hg₂ : g₂.IsSmooth)
    (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₁) (hα₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₂)
    (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hα₁pos : ∀ x, 0 < α₁ x) (hα₂pos : ∀ x, 0 < α₂ x)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (hDN₂ : SameSurfacePDN hc horient he₂ he₂Top g₁ α₁ g₂ α₂)
    (hDNᵣ : SameSurfacePDN hc horient heᵣ heᵣTop g₁ σ₁ g₂ σ₂) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      (∀ x, α₂ (Φ x) = α₁ x) ∧
      SurfaceConductivityDensity.PullbackEq c Φ
        (SurfaceConductivityDensity.ofQuadraticMetric hc horient g₁ α₁ hα₁.continuous hα₁pos)
        (SurfaceConductivityDensity.ofQuadraticMetric hc horient g₂ α₂ hα₂.continuous hα₂pos) ∧
      MetricPullbackInCharts c Φ (g₁.effectiveMetric eᵣ.toReal σ₁ hσ₁.continuous hσ₁pos)
        (g₂.effectiveMetric eᵣ.toReal σ₂ hσ₂.continuous hσ₂pos) := by
  have hlin := quadPremise e₂ he₂ he₂Top h₂ g₁ g₂ hg₁ hg₂ α₁ α₂ hα₁ hα₂ hα₁pos hα₂pos hDN₂
  obtain ⟨Φ₂, hfix₂, hpull₂⟩ := theorem_A1_inverse_unconditional hc horient hcover root hroot hbd
    _ _ (wr_ofQuadraticMetric_isSmooth_of_contMDiff hc horient g₁ hg₁ α₁ hα₁ hα₁pos)
    (wr_ofQuadraticMetric_isSmooth_of_contMDiff hc horient g₂ hg₂ α₂ hα₂ hα₂pos) hlin
  obtain ⟨Φr, hfixr, hpullr⟩ := nonlinPremise hᵣ g₁ g₂ hg₁ hg₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos hDNᵣ
  obtain ⟨-, Φ, hfix, hα, h2, hr⟩ := mixed_common_map hc horient hcover hbd g₁ g₂ hg₁
    α₁ α₂ hα₁.continuous hα₂.continuous hα₁pos hα₂pos eᵣ.toReal σ₁ σ₂ hσ₁.continuous
    hσ₂.continuous hσ₁pos hσ₂pos Φ₂ Φr hfix₂ hfixr hpull₂ hpullr
  exact ⟨Φ, hfix, hα, h2, hr⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 190000 in
/-- **Theorem 11.5, forward direction (conditional geometric assembly).** Let `p < q` be the
exponents `2` and `r ≠ 2` in some order (so `q = max(2, r)`; this covers both `r < 2` and
`r > 2`). Suppose the mixed boundary maps of smooth data `(g₁, α₁, σ₁)` and `(g₂, α₂, σ₂)`
agree on smooth traces for every subordinate partition. Then, **assuming** the open premises
`MixedQuadraticLinearDNPremise` and `PDNEffectiveMetricRecoveryPremise` (required at both
exponents; at the exponent `2` it is vacuous by `pdnEffectiveMetricRecoveryPremise_of_toReal_eq_two`),
there is a single smooth boundary-fixing `Φ` satisfying `eq:mixgauge`:
`α₂ ∘ Φ = α₁` and `Φ^* (σ₂^{2/(2-r)} g₂) = σ₁^{2/(2-r)} g₁`. -/
theorem mixed_common_map_of_sameMixedDN [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hlt : p < q)
    {r : ℝ} (hr : r ≠ 2) (hpType : p.toReal = 2 ∨ p.toReal = r)
    (hqType : q.toReal = 2 ∨ q.toReal = r)
    (quadPremise : MixedQuadraticLinearDNPremise hc horient)
    (nonlinPremiseP : PDNEffectiveMetricRecoveryPremise hc horient hp hpTop)
    (nonlinPremiseQ : PDNEffectiveMetricRecoveryPremise hc horient hq hqTop)
    (g₁ g₂ : SurfaceMetricInCharts c) (hg₁ : g₁.IsSmooth) (hg₂ : g₂.IsSmooth)
    (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₁) (hα₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₂)
    (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hα₁pos : ∀ x, 0 < α₁ x) (hα₂pos : ∀ x, 0 < α₂ x)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (hmix : ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
      (hρ : ρ.IsSubordinate (fun i => (c i).source)),
      ∀ f ∈ smoothSurfaceTraceSubmodule c hc horient hqTop hq,
      ∀ k ∈ smoothSurfaceTraceSubmodule c hc horient hqTop hq,
        fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient g₁
          (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ) f k =
        fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient g₂
          (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ) f k) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      (∀ x, α₂ (Φ x) = α₁ x) ∧
      MetricPullbackInCharts c Φ (g₁.effectiveMetric r σ₁ hσ₁.continuous hσ₁pos)
        (g₂.effectiveMetric r σ₂ hσ₂.continuous hσ₂pos) := by
  have hw (α σ : M → ℝ) (hα : Continuous α) (hσ : Continuous σ) (s : ℝ) :
      Continuous (mixedWeight α σ s) := mixedWeight_continuous hα hσ s
  obtain ⟨hP, hQ⟩ := sameSurfacePDN_of_sameMixedDN hc horient hcover root hroot hp hpTop hq hqTop
    hlt g₁ g₂ _ _ _ _ (hw _ _ hα₁.continuous hσ₁.continuous _)
    (hw _ _ hα₁.continuous hσ₁.continuous _) (hw _ _ hα₂.continuous hσ₂.continuous _)
    (hw _ _ hα₂.continuous hσ₂.continuous _) (mixedWeight_pos hα₁pos hσ₁pos _)
    (mixedWeight_pos hα₁pos hσ₁pos _) (mixedWeight_pos hα₂pos hσ₂pos _)
    (mixedWeight_pos hα₂pos hσ₂pos _) hmix
  have hne : p.toReal ≠ q.toReal := (ENNReal.toReal_strict_mono hqTop hlt).ne
  rcases hpType with hp2 | hpr
  · -- `p = 2 < q = r`
    have hqr : q.toReal = r := hqType.resolve_left fun h => hne (hp2.trans h.symm)
    have hq2 : q.toReal ≠ 2 := hqr ▸ hr
    rw [mixedWeight_of_eq_two hp2, mixedWeight_of_eq_two hp2] at hP
    rw [mixedWeight_of_ne_two hq2, mixedWeight_of_ne_two hq2] at hQ
    obtain ⟨Φ, hfix, hα, -, hpull⟩ := mixed_common_map_of_samePureDN hc horient hcover root hroot
      hbd quadPremise hp hpTop hq hqTop hp2 hq2 nonlinPremiseQ g₁ g₂ hg₁ hg₂ α₁ α₂ σ₁ σ₂
      hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos hσ₁pos hσ₂pos hP hQ
    rw [hqr] at hpull
    exact ⟨Φ, hfix, hα, hpull⟩
  · -- `p = r < q = 2`
    have hq2 : q.toReal = 2 := hqType.resolve_right fun h => hne (hpr.trans h.symm)
    have hp2 : p.toReal ≠ 2 := hpr ▸ hr
    rw [mixedWeight_of_ne_two hp2, mixedWeight_of_ne_two hp2] at hP
    rw [mixedWeight_of_eq_two hq2, mixedWeight_of_eq_two hq2] at hQ
    obtain ⟨Φ, hfix, hα, -, hpull⟩ := mixed_common_map_of_samePureDN hc horient hcover root hroot
      hbd quadPremise hq hqTop hp hpTop hq2 hp2 nonlinPremiseP g₁ g₂ hg₁ hg₂ α₁ α₂ σ₁ σ₂
      hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos hσ₁pos hσ₂pos hQ hP
    rw [hpr] at hpull
    exact ⟨Φ, hfix, hα, hpull⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.mixedWeight_of_eq_two
#print axioms PLaplaceGenus.mixedWeight_of_ne_two
#print axioms PLaplaceGenus.pdnEffectiveMetricRecoveryPremise_of_toReal_eq_two
#print axioms PLaplaceGenus.sameSurfacePDN_of_sameMixedDN
#print axioms PLaplaceGenus.mixed_common_map_of_samePureDN
#print axioms PLaplaceGenus.mixed_common_map_of_sameMixedDN
