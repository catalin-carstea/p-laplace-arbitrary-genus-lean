import ReconstructionCallersAnyAtlas
import SurfaceIntrinsicEffectiveMetric
import SurfaceJetsFromSmooth
import MixedGaugeConverse

/-!
# Theorem 1.3 feed: weighted data are unit-weight data of the effective metric

For `p ≠ 2` and a continuous positive weight `σ`, the reduced `p`-energy of `(g, σ)` is the
reduced unit-weight energy of the intrinsic effective metric `σ^{2/(2-p)} g`, as a function on
the same trace space with the same partition (`reconstructionEffective_reducedEnergy_eq`). This
lifts the flux-level identity `surface_metricFlux_intrinsic_effectiveMetric` to the energy and
hence to the DN level.

* `reconstructionEffective_sameSurfacePDN`: equal weighted DN maps of `(g₁, σ₁)` and
  `(g₂, σ₂)` are equal unit-weight DN maps of the two effective metrics.
* `reconstructionEffective_isSmooth`: the effective metric of a smooth metric and a smooth
  positive weight has smooth chart readings up to the boundary.
* `reconstruction_theorem_1_3_effectiveConclusion`: the `_anyAtlas` 1.1 caller applied to the
  effective metrics gives `ReconstructionConclusion` for them.
* `reconstruction_theorem_1_3_weight_eq`: for a known metric `g`, `Φ = id` and `σ₁ = σ₂`.
* `reconstruction_pDNEffectiveMetricRecovery_ofIntrinsic`: the conclusion of
  `PDNEffectiveMetricRecoveryPremise` for chart metrics read from intrinsic metrics.
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti
open scoped Manifold ENNReal ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

omit [Fact (1 ≤ p)] in
/-- `p ≠ 2` as an extended real gives `p.toReal ≠ 2`. -/
theorem reconstructionEffective_toReal_ne_two (hpTop : p ≠ ⊤) (hp₂ : p ≠ 2) : p.toReal ≠ 2 := by
  intro h
  apply hp₂
  rw [← ENNReal.ofReal_toReal hpTop, h]
  norm_num

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Energy-level identification.** For `p ≠ 2`, the reduced energy of `(g, σ)` equals the
reduced unit-weight energy of the effective metric `σ^{2/(2-p)} g`. -/
theorem reconstructionEffective_reducedEnergy_eq (hp₂ : p ≠ 2)
    (g : IntrinsicMetric M) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    surfaceReducedEnergy hp hpTop c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g) σ ρ hρ =
      reconstructionEnergy hc horient hp hpTop (g.effectiveMetric p.toReal σ hσ hσpos) ρ hρ := by
  have hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
  have hp₂R := reconstructionEffective_toReal_ne_two hpTop hp₂
  have hbulk : (fun u => surfaceBulk hpTop c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g)
        σ ρ hρ u) =
      (fun u => surfaceBulk hpTop c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc
        (g.effectiveMetric p.toReal σ hσ hσpos)) (fun _ => 1) ρ hρ u) := by
    funext u
    rw [mg_surfaceBulk_eq_metricFlux c hc horient hp hpTop,
      mg_surfaceBulk_eq_metricFlux c hc horient hp hpTop]
    refine congrArg (fun t : ℝ => t / p.toReal) ?_
    have h := surface_metricFlux_intrinsic_effectiveMetric hc horient hpR hp₂R g σ hσ hσpos ρ
      u.1 u.1
    have hw : (surfaceWeightedPartition c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc
        (g.effectiveMetric p.toReal σ hσ hσpos)) (fun _ => 1) ρ hρ).weighted =
        fun i x => ρ i ((c i).coordinates.symm x) := by
      funext i x
      change ρ i ((c i).coordinates.symm x) * 1 = ρ i ((c i).coordinates.symm x)
      exact mul_one _
    rw [hw]
    exact h.symm
  funext f
  change sInf ((fun u => surfaceBulk hpTop c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g)
        σ ρ hρ u) '' {v | surfaceBoundaryTraceL c hc horient hp hpTop v = f}) =
    sInf ((fun u => surfaceBulk hpTop c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc
        (g.effectiveMetric p.toReal σ hσ hσpos)) (fun _ => 1) ρ hρ u) ''
      {v | surfaceBoundaryTraceL c hc horient hp hpTop v = f})
  rw [hbulk]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- **DN-level identification.** For `p ≠ 2`, equal weighted DN maps of `(g₁, σ₁)` and
`(g₂, σ₂)` are equal unit-weight DN maps of the effective metrics. -/
theorem reconstructionEffective_sameSurfacePDN (hp₂ : p ≠ 2)
    (g₁ g₂ : IntrinsicMetric M) (σ₁ σ₂ : M → ℝ) (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (hDN : SameSurfacePDN hc horient hp hpTop (SurfaceMetricInCharts.ofIntrinsic c hc g₁) σ₁
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂) σ₂) :
    SameSurfacePDN hc horient hp hpTop
      (SurfaceMetricInCharts.ofIntrinsic c hc (g₁.effectiveMetric p.toReal σ₁ hσ₁ hσ₁pos))
      (fun _ => 1)
      (SurfaceMetricInCharts.ofIntrinsic c hc (g₂.effectiveMetric p.toReal σ₂ hσ₂ hσ₂pos))
      (fun _ => 1) := by
  intro ρ hρ
  have h := hDN ρ hρ
  rw [reconstructionEffective_reducedEnergy_eq hc horient hp hpTop hp₂ g₁ σ₁ hσ₁ hσ₁pos ρ hρ,
    reconstructionEffective_reducedEnergy_eq hc horient hp hpTop hp₂ g₂ σ₂ hσ₂ hσ₂pos ρ hρ] at h
  exact h

omit [Fintype ι] in
/-- The effective metric of a smooth metric and a smooth positive weight is smooth up to the
boundary in every chart. -/
theorem reconstructionEffective_isSmooth (g : IntrinsicMetric M)
    (hg : (SurfaceMetricInCharts.ofIntrinsic c hc g).IsSmooth) (r : ℝ) (σ : M → ℝ)
    (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x) :
    (SurfaceMetricInCharts.ofIntrinsic c hc
      (g.effectiveMetric r σ hσ.continuous hσpos)).IsSmooth := by
  intro i k l
  have hs := DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hσ i
  have hw : ContDiffOn ℝ ∞ (fun q => (σ ∘ (c i).coordinates.symm) q ^ (2 / (2 - r)))
      (c i).coordinateClosure :=
    hs.rpow_const_of_ne fun q _ => (hσpos _).ne'
  exact hw.mul (hg i k l)

variable [CompactSpace M] [ConnectedSpace M]

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Theorem 1.3, first assertion (conditional caller).** For `p ≠ 2`, smooth metrics and
smooth positive weights, equal weighted DN maps give one smooth orientation-preserving
boundary-fixing `Φ` with `Φ^* (σ₂^{2/(2-p)} g₂) = σ₁^{2/(2-p)} g₁`, under the local premises of
the 1.1 caller instantiated at the two effective metrics. -/
theorem reconstruction_theorem_1_3_effectiveConclusion
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g₁ g₂ : IntrinsicMetric M)
    (hg₁ : (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth)
    (hg₂ : (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth)
    (σ₁ σ₂ : M → ℝ) (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (witness : ReconstructionNoncriticalWitnessPremise hc horient hp hpTop
      (g₁.effectiveMetric p.toReal σ₁ hσ₁.continuous hσ₁pos))
    (transfer : ReconstructionNoncriticalTransferPremise hc horient hp hpTop
      (g₁.effectiveMetric p.toReal σ₁ hσ₁.continuous hσ₁pos)
      (g₂.effectiveMetric p.toReal σ₂ hσ₂.continuous hσ₂pos))
    (smooth : ReconstructionLinearizedSmoothPremise hc horient hp hpTop)
    (hDN : SameSurfacePDN hc horient hp hpTop (SurfaceMetricInCharts.ofIntrinsic c hc g₁) σ₁
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂) σ₂) :
    ReconstructionConclusion hc (g₁.effectiveMetric p.toReal σ₁ hσ₁.continuous hσ₁pos)
      (g₂.effectiveMetric p.toReal σ₂ hσ₂.continuous hσ₂pos) :=
  reconstruction_theorem_1_1_inverse_anyAtlas hc horient hp hpTop hp₂ hinner root hroot hbd _ _
    (reconstructionEffective_isSmooth hc g₁ hg₁ _ σ₁ hσ₁ hσ₁pos)
    (reconstructionEffective_isSmooth hc g₂ hg₂ _ σ₂ hσ₂ hσ₂pos) witness transfer smooth
    (reconstructionEffective_sameSurfacePDN hc horient hp hpTop hp₂ g₁ g₂ σ₁ σ₂ hσ₁.continuous
      hσ₂.continuous hσ₁pos hσ₂pos hDN)

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Theorem 1.3, known metric (conditional caller).** For `p ≠ 2`, a smooth metric `g` and
smooth positive weights, equal weighted DN maps of `(g, σ₁)` and `(g, σ₂)` give `σ₁ = σ₂`, and
the recovered map is the identity, under the local premises of the 1.1 caller at the effective
metrics. -/
theorem reconstruction_theorem_1_3_weight_eq
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g : IntrinsicMetric M) (hg : (SurfaceMetricInCharts.ofIntrinsic c hc g).IsSmooth)
    (σ₁ σ₂ : M → ℝ) (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (witness : ReconstructionNoncriticalWitnessPremise hc horient hp hpTop
      (g.effectiveMetric p.toReal σ₁ hσ₁.continuous hσ₁pos))
    (transfer : ReconstructionNoncriticalTransferPremise hc horient hp hpTop
      (g.effectiveMetric p.toReal σ₁ hσ₁.continuous hσ₁pos)
      (g.effectiveMetric p.toReal σ₂ hσ₂.continuous hσ₂pos))
    (smooth : ReconstructionLinearizedSmoothPremise hc horient hp hpTop)
    (hDN : SameSurfacePDN hc horient hp hpTop (SurfaceMetricInCharts.ofIntrinsic c hc g) σ₁
      (SurfaceMetricInCharts.ofIntrinsic c hc g) σ₂) :
    (∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧ (Φ : M → M) = id) ∧
      σ₁ = σ₂ := by
  obtain ⟨Φ, hfix, hor, hiso, -⟩ := reconstruction_theorem_1_3_effectiveConclusion hc horient hp
    hpTop hp₂ hinner root hroot hbd g g hg hg σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos witness transfer
    smooth hDN
  obtain ⟨hid, hσ⟩ := eq_id_and_weight_eq_of_preserves_effectiveMetric hc horient hinner hbd g hg
    (reconstructionEffective_toReal_ne_two hpTop hp₂) σ₁ σ₂ hσ₁.continuous hσ₂.continuous
    hσ₁pos hσ₂pos Φ hfix hor hiso
  exact ⟨⟨Φ, hfix, hid⟩, hσ⟩

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- **`PDNEffectiveMetricRecoveryPremise` for intrinsic metrics.** The conclusion of the premise
for the chart readings of two smooth intrinsic metrics, under the local premises of the 1.1
caller at the effective metrics. The premise itself quantifies over all chart metrics on `c`;
the missing step to it is the realization of a chart metric as an intrinsic metric. -/
theorem reconstruction_pDNEffectiveMetricRecovery_ofIntrinsic
    (hp₂ : p.toReal ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (witness : ∀ g : IntrinsicMetric M, (SurfaceMetricInCharts.ofIntrinsic c hc g).IsSmooth →
      ReconstructionNoncriticalWitnessPremise hc horient hp hpTop g)
    (transfer : ∀ g₁ g₂ : IntrinsicMetric M, (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth →
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth →
      ReconstructionNoncriticalTransferPremise hc horient hp hpTop g₁ g₂)
    (smooth : ReconstructionLinearizedSmoothPremise hc horient hp hpTop)
    (g₁ g₂ : IntrinsicMetric M)
    (hg₁ : (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth)
    (hg₂ : (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth)
    (σ₁ σ₂ : M → ℝ) (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (hDN : SameSurfacePDN hc horient hp hpTop (SurfaceMetricInCharts.ofIntrinsic c hc g₁) σ₁
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂) σ₂) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      MetricPullbackInCharts c Φ
        ((SurfaceMetricInCharts.ofIntrinsic c hc g₁).effectiveMetric p.toReal σ₁ hσ₁.continuous
          hσ₁pos)
        ((SurfaceMetricInCharts.ofIntrinsic c hc g₂).effectiveMetric p.toReal σ₂ hσ₂.continuous
          hσ₂pos) := by
  have hp₂' : p ≠ 2 := by
    rintro rfl
    exact hp₂ (by norm_num)
  have hs₁ := reconstructionEffective_isSmooth hc g₁ hg₁ p.toReal σ₁ hσ₁ hσ₁pos
  have hs₂ := reconstructionEffective_isSmooth hc g₂ hg₂ p.toReal σ₂ hσ₂ hσ₂pos
  obtain ⟨Φ, hfix, -, -, hpull⟩ := reconstruction_theorem_1_3_effectiveConclusion hc horient hp
    hpTop hp₂' hinner root hroot hbd g₁ g₂ hg₁ hg₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos
    (witness _ hs₁) (transfer _ _ hs₁ hs₂) smooth hDN
  exact ⟨Φ, hfix, hpull⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionEffective_toReal_ne_two
#print axioms PLaplaceGenus.reconstructionEffective_reducedEnergy_eq
#print axioms PLaplaceGenus.reconstructionEffective_sameSurfacePDN
#print axioms PLaplaceGenus.reconstructionEffective_isSmooth
#print axioms PLaplaceGenus.reconstruction_theorem_1_3_effectiveConclusion
#print axioms PLaplaceGenus.reconstruction_theorem_1_3_weight_eq
#print axioms PLaplaceGenus.reconstruction_pDNEffectiveMetricRecovery_ofIntrinsic
