import Proof.Glue.GlueMixed
import Proof.Glue.ReconstructionLocalTransfer
import Proof.Glue.ImmersionDeveloping

/-!
# Theorem 11.5 (conditional)

The draft statement of Theorem 11.5, with the noncritical witness and transfer premises at both
exponents `p` and `q` as leading hypotheses for smooth metrics (only the exponent `r ≠ 2` is used,
at the effective metrics `σ^{2/(2-r)} g`, which are smooth).

* forward: equal mixed maps give equal pure maps at both exponents
  (`sameSurfacePDN_of_sameMixedDN`); at the exponent `2`, `mixedQuadraticLinearDNPremise_holds`
  and Theorem A.1 give `Φ₂` with `α₂ ∘ Φ₂ = α₁`; at the exponent `r`,
  `reconstruction_theorem_1_3_effectiveConclusion` gives `Φ_r`, an isometry of the effective
  metrics; `mixed_common_map` gives `Φ₂ = Φ_r`.
* converse: `glue_mixedReducedEnergy_eq_of_mixedGauge` (any admissible family).
* known metric: `eq_id_and_weight_eq_of_preserves_effectiveMetric_of_boundaryFixing`.
-/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology

set_option autoImplicit false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- Forward geometric assembly of Theorem 11.5 from the two pure maps: equal quadratic maps of
`(gⱼ, αⱼ)` and equal `r`-maps of `(gⱼ, σⱼ)` give one smooth boundary-fixing `Φ` with
`α₂ ∘ Φ = α₁` and `Φ^*(σ₂^{2/(2-r)} g₂) = σ₁^{2/(2-r)} g₁` pointwise. -/
theorem glue_mixed_forward_of_pure_guarded
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {e₂ eᵣ : ℝ≥0∞} [Fact (1 ≤ e₂)] [Fact (1 ≤ eᵣ)] (he₂ : 1 < e₂) (he₂Top : e₂ ≠ ⊤)
    (heᵣ : 1 < eᵣ) (heᵣTop : eᵣ ≠ ⊤) (h₂ : e₂.toReal = 2) {r : ℝ} (hr : r ≠ 2)
    (hᵣ : eᵣ.toReal = r)
    (hwitness : ∀ g : IntrinsicMetric M,
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g) →
      ReconstructionNoncriticalWitnessPremise hc horient heᵣ heᵣTop g)
    (htransfer : eᵣ ≠ 2 → ∀ g₁ g₂ : IntrinsicMetric M,
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g₁) →
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g₂) →
      ReconstructionNoncriticalTransferPremise hc horient heᵣ heᵣTop g₁ g₂)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₁) (hα₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₂)
    (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hα₁pos : ∀ x, 0 < α₁ x) (hα₂pos : ∀ x, 0 < α₂ x)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (hDN₂ : SameSurfacePDN hc horient he₂ he₂Top
      (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric) α₁
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric) α₂)
    (hDNᵣ : SameSurfacePDN hc horient heᵣ heᵣTop
      (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric) σ₁
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric) σ₂) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      (∀ x, α₂ (Φ x) = α₁ x) ∧
      ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
        σ₂ (Φ x) ^ (2 / (2 - r)) *
            g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
          σ₁ x ^ (2 / (2 - r)) * g₁.inner x v w := by
  have hg₁ := glue_ofIntrinsic_isSmooth hc g₁
  have hg₂ := glue_ofIntrinsic_isSmooth hc g₂
  have hlin := mixedQuadraticLinearDNPremise_holds hc horient hcover root hroot e₂ he₂ he₂Top h₂
    _ _ hg₁ hg₂ α₁ α₂ hα₁ hα₂ hα₁pos hα₂pos hDN₂
  obtain ⟨Φ₂, hfix₂, hpull₂⟩ := (linearGaugeEquivalence hc horient hcover root hroot hbd _ _
    (wr_ofQuadraticMetric_isSmooth_of_contMDiff hc horient _ hg₁ α₁ hα₁ hα₁pos)
    (wr_ofQuadraticMetric_isSmooth_of_contMDiff hc horient _ hg₂ α₂ hα₂ hα₂pos)).mp hlin
  have heᵣ₂ : eᵣ ≠ 2 := by
    rintro rfl
    apply hr
    rw [← hᵣ]
    norm_num
  have hE (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane
      (TangentSpace (𝓡∂ 2) : M → Type)) (σ : M → ℝ) (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ)
      (hσpos : ∀ x, 0 < σ x) :
      ∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric =
          IntrinsicMetric.effectiveMetric g.toContinuousRiemannianMetric eᵣ.toReal σ
            hσ.continuous hσpos :=
    ⟨glueSmoothEffectiveMetric g eᵣ.toReal σ hσ hσpos,
      glueSmoothEffectiveMetric_toContinuous g eᵣ.toReal σ hσ hσpos⟩
  obtain ⟨Φr, hfixr, -, hisor, hpullr⟩ := reconstruction_theorem_1_3_effectiveConclusion hc
    horient heᵣ heᵣTop heᵣ₂ hcover root hroot hbd g₁.toContinuousRiemannianMetric
    g₂.toContinuousRiemannianMetric hg₁ hg₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos
    (hwitness _ (hE g₁ σ₁ hσ₁ hσ₁pos)) (htransfer heᵣ₂ _ _ (hE g₁ σ₁ hσ₁ hσ₁pos) (hE g₂ σ₂ hσ₂ hσ₂pos))
    (reconstructionLinearizedSmoothPremise_of_noncritical hc horient heᵣ heᵣTop hcover) hDNᵣ
  obtain ⟨heq, -⟩ := mixed_common_map hc horient hcover hbd _ _ hg₁ α₁ α₂ hα₁.continuous
    hα₂.continuous hα₁pos hα₂pos eᵣ.toReal σ₁ σ₂ hσ₁.continuous hσ₂.continuous hσ₁pos hσ₂pos
    Φ₂ Φr hfix₂ hfixr hpull₂ hpullr
  have hαΦ₂ : (fun x => α₂ (Φ₂ x)) = α₁ := by
    refine wr_eq_of_eqOn_interior (hα₂.continuous.comp Φ₂.continuous) hα₁.continuous
      fun x hint => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ▸ mem_univ x)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover ▸ mem_univ (Φ₂ x))
    exact wr_weight_comp_of_pullbackEq hc horient _ _ α₁ α₂ hα₁.continuous hα₂.continuous
      hα₁pos hα₂pos hpull₂ ((c i).innerSource_subset_source hi)
      ((c j).innerSource_subset_source hj) hint
  refine ⟨Φr, hfixr, fun x => ?_, ?_⟩
  · rw [← congrFun heq x]
    exact congrFun hαΦ₂ x
  · have h := (glue_preserves_effective_iff g₁ g₂ eᵣ.toReal σ₁ σ₂ hσ₁.continuous hσ₂.continuous
      hσ₁pos hσ₂pos Φr).mp hisor
    rw [hᵣ] at h
    exact h

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- **Theorem 11.5 (conditional).** The draft statement of Theorem 11.5, with the noncritical
witness and transfer premises (at both exponents) as leading hypotheses for smooth metrics. -/
theorem theorem_11_5_conditional_guarded
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hlt : p < q) {r : ℝ} (hr : r ≠ 2)
    (hexp : (p.toReal = 2 ∧ q.toReal = r) ∨ (p.toReal = r ∧ q.toReal = 2))
    (hwitnessP : ∀ g : IntrinsicMetric M,
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g) →
      ReconstructionNoncriticalWitnessPremise hc horient hp hpTop g)
    (htransferP : p ≠ 2 → ∀ g₁ g₂ : IntrinsicMetric M,
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g₁) →
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g₂) →
      ReconstructionNoncriticalTransferPremise hc horient hp hpTop g₁ g₂)
    (hwitnessQ : ∀ g : IntrinsicMetric M,
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g) →
      ReconstructionNoncriticalWitnessPremise hc horient hq hqTop g)
    (htransferQ : q ≠ 2 → ∀ g₁ g₂ : IntrinsicMetric M,
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g₁) →
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g₂) →
      ReconstructionNoncriticalTransferPremise hc horient hq hqTop g₁ g₂)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₁) (hα₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₂)
    (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hα₁pos : ∀ x, 0 < α₁ x) (hα₂pos : ∀ x, 0 < α₂ x)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x) :
    let sameMixedDN : Prop :=
      ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
        (hρ : ρ.IsSubordinate (fun i => (c i).source)),
        fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient
            (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric)
            (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ) =
          fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient
            (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric)
            (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ)
    (sameMixedDN ↔
      ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
        (∀ x, α₂ (Φ x) = α₁ x) ∧
        ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
          σ₂ (Φ x) ^ (2 / (2 - r)) *
              g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
            σ₁ x ^ (2 / (2 - r)) * g₁.inner x v w) ∧
    (g₁ = g₂ → sameMixedDN → α₁ = α₂ ∧ σ₁ = σ₂) := by
  intro sameMixedDN
  have hpType : p.toReal = 2 ∨ p.toReal = r :=
    hexp.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hqType : q.toReal = 2 ∨ q.toReal = r :=
    hexp.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have fwd : sameMixedDN →
      ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
        (∀ x, α₂ (Φ x) = α₁ x) ∧
        ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
          σ₂ (Φ x) ^ (2 / (2 - r)) *
              g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
            σ₁ x ^ (2 / (2 - r)) * g₁.inner x v w := by
    intro hmix
    have hmix' : ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
        (hρ : ρ.IsSubordinate (fun i => (c i).source)),
        ∀ f ∈ smoothSurfaceTraceSubmodule c hc horient hqTop hq,
        ∀ k ∈ smoothSurfaceTraceSubmodule c hc horient hqTop hq,
          fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient
            (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric)
            (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ) f k =
          fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient
            (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric)
            (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ) f k :=
      fun ρ hρ f _ k _ => by rw [hmix ρ hρ]
    obtain ⟨hDNp, hDNq⟩ := sameSurfacePDN_of_sameMixedDN hc horient hcover root hroot hp hpTop hq
      hqTop hlt _ _ _ _ _ _ (mixedWeight_continuous hα₁.continuous hσ₁.continuous _)
      (mixedWeight_continuous hα₁.continuous hσ₁.continuous _)
      (mixedWeight_continuous hα₂.continuous hσ₂.continuous _)
      (mixedWeight_continuous hα₂.continuous hσ₂.continuous _)
      (mixedWeight_pos hα₁pos hσ₁pos _) (mixedWeight_pos hα₁pos hσ₁pos _)
      (mixedWeight_pos hα₂pos hσ₂pos _) (mixedWeight_pos hα₂pos hσ₂pos _) hmix'
    rcases hexp with ⟨h2, hr'⟩ | ⟨hr', h2⟩
    · have hne : q.toReal ≠ 2 := by rw [hr']; exact hr
      rw [mixedWeight_of_eq_two h2, mixedWeight_of_eq_two h2] at hDNp
      rw [mixedWeight_of_ne_two hne, mixedWeight_of_ne_two hne] at hDNq
      exact glue_mixed_forward_of_pure_guarded c hc horient hcover root hroot hbd hp hpTop hq hqTop h2 hr
        hr' hwitnessQ htransferQ g₁ g₂ α₁ α₂ σ₁ σ₂ hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos hσ₁pos hσ₂pos
        hDNp hDNq
    · have hne : p.toReal ≠ 2 := by rw [hr']; exact hr
      rw [mixedWeight_of_eq_two h2, mixedWeight_of_eq_two h2] at hDNq
      rw [mixedWeight_of_ne_two hne, mixedWeight_of_ne_two hne] at hDNp
      exact glue_mixed_forward_of_pure_guarded c hc horient hcover root hroot hbd hq hqTop hp hpTop h2 hr
        hr' hwitnessP htransferP g₁ g₂ α₁ α₂ σ₁ σ₂ hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos hσ₁pos hσ₂pos
        hDNq hDNp
  refine ⟨⟨fwd, ?_⟩, ?_⟩
  · rintro ⟨Φ, hfix, hα, hpt⟩ ρ hρ
    rw [glue_mixedReducedEnergy_eq_of_mixedGauge c hc horient hcover hbd hp hpTop hq hqTop hlt.le
      hr hpType hqType _ _ α₁ α₂ σ₁ σ₂ hα₁.continuous hα₁pos hσ₁.continuous hσ₂.continuous hσ₁pos
      hσ₂pos Φ hfix hα ((glue_preserves_effective_iff g₁ g₂ r σ₁ σ₂ hσ₁.continuous hσ₂.continuous
        hσ₁pos hσ₂pos Φ).mpr hpt) ρ hρ]
  · intro hg hmix
    subst hg
    obtain ⟨Φ, hfix, hα, hpt⟩ := fwd hmix
    have hiso := (glue_preserves_effective_iff g₁ g₁ r σ₁ σ₂ hσ₁.continuous hσ₂.continuous
      hσ₁pos hσ₂pos Φ).mpr hpt
    obtain ⟨hid, hσ⟩ := eq_id_and_weight_eq_of_preserves_effectiveMetric_of_boundaryFixing hc
      horient hcover hbd _ (glue_ofIntrinsic_isSmooth hc g₁) hr σ₁ σ₂ hσ₁.continuous
      hσ₂.continuous hσ₁pos hσ₂pos Φ hfix hiso
    refine ⟨funext fun x => ?_, hσ⟩
    have h := hα x
    rw [hid] at h
    exact h.symm

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- **Theorem 11.5, witness-conditional.** `theorem_11_5_conditional` with both transfer premises
discharged (each is used only at an exponent `≠ 2`, where the developing adapter applies). -/
theorem theorem_11_5_of_witness
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hlt : p < q) {r : ℝ} (hr : r ≠ 2)
    (hexp : (p.toReal = 2 ∧ q.toReal = r) ∨ (p.toReal = r ∧ q.toReal = 2))
    (hwitnessP : ∀ g : IntrinsicMetric M,
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g) →
      ReconstructionNoncriticalWitnessPremise hc horient hp hpTop g)
    (hwitnessQ : ∀ g : IntrinsicMetric M,
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g) →
      ReconstructionNoncriticalWitnessPremise hc horient hq hqTop g)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₁) (hα₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₂)
    (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hα₁pos : ∀ x, 0 < α₁ x) (hα₂pos : ∀ x, 0 < α₂ x)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x) :
    let sameMixedDN : Prop :=
      ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
        (hρ : ρ.IsSubordinate (fun i => (c i).source)),
        fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient
            (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric)
            (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ) =
          fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient
            (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric)
            (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ)
    (sameMixedDN ↔
      ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
        (∀ x, α₂ (Φ x) = α₁ x) ∧
        ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
          σ₂ (Φ x) ^ (2 / (2 - r)) *
              g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
            σ₁ x ^ (2 / (2 - r)) * g₁.inner x v w) ∧
    (g₁ = g₂ → sameMixedDN → α₁ = α₂ ∧ σ₁ = σ₂) := by
  have : Nonempty (SurfaceExtension.Boundary M) := ⟨⟨hbd.some, hbd.some_mem⟩⟩
  obtain ⟨l, K, hK, -, hKo, hRef⟩ :=
    ImmersionGlue.exists_positiveDeveloping_of_orientedAtlas hc horient hcover g₁
  exact theorem_11_5_conditional_guarded c hc horient hcover root hroot hbd hp hpTop hq hqTop hlt
    hr hexp hwitnessP (by
      rintro hne _ _ ⟨gs₁, rfl⟩ ⟨gs₂, rfl⟩
      exact reconstructionNoncriticalTransferPremise_of_developing hc horient hp hpTop hne hcover root
        hroot (Manifold.Orientation.mk l) l.boundary (boundaryOrientation_mk l) K hK hKo hRef hbd
        gs₁ gs₂) hwitnessQ (by
      rintro hne _ _ ⟨gs₁, rfl⟩ ⟨gs₂, rfl⟩
      exact reconstructionNoncriticalTransferPremise_of_developing hc horient hq hqTop hne hcover root
        hroot (Manifold.Orientation.mk l) l.boundary (boundaryOrientation_mk l) K hK hKo hRef hbd
        gs₁ gs₂) g₁ g₂ α₁ α₂ σ₁ σ₂ hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos
    hσ₁pos hσ₂pos

end PLaplaceGenus

#print axioms PLaplaceGenus.glue_mixed_forward_of_pure_guarded
#print axioms PLaplaceGenus.theorem_11_5_conditional_guarded
#print axioms PLaplaceGenus.theorem_11_5_of_witness
