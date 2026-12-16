import Proof.Glue.GlueMixed
import Proof.Glue.ReconstructionLocalTransfer
import Proof.Glue.ImmersionDeveloping

/-!
# Theorem 1.3 (conditional)

The draft statement of Theorem 1.3, with the noncritical witness and transfer premises as
leading hypotheses for smooth metrics. They are used only at the effective metrics
`σ^{2/(2-p)} g` of smooth data, which are smooth (`glueSmoothEffectiveMetric`).

* (i) `→`: `reconstruction_theorem_1_3_effectiveConclusion` (any atlas, smoothness discharged).
* (i) `←`: `glue_sameSurfacePDN_of_effectiveIsometry` (no orientation hypothesis needed).
* (ii), `p ≠ 2`: `reconstruction_theorem_1_3_weight_eq`.
* (ii), `p = 2`: `mixedQuadraticLinearDNPremise_holds` (equal quadratic DN maps are equal weak
  linear DN maps) and `weight_eq_iff_sameWeakLinearDN_quadratic`; no premise.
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
/-- **Theorem 1.3 (conditional).** -/
theorem theorem_1_3_conditional_guarded
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hwitness : ∀ g : IntrinsicMetric M,
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g) →
      ReconstructionNoncriticalWitnessPremise hc horient hp hpTop g)
    (htransfer : p ≠ 2 → ∀ g₁ g₂ : IntrinsicMetric M,
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g₁) →
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g₂) →
      ReconstructionNoncriticalTransferPremise hc horient hp hpTop g₁ g₂)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ₁ σ₂ : M → ℝ) (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x) :
    (p ≠ 2 →
      (SameSurfacePDN hc horient hp hpTop
          (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric) σ₁
          (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric) σ₂ ↔
        ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
          ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
            σ₂ (Φ x) ^ (2 / (2 - p.toReal)) *
                g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
              σ₁ x ^ (2 / (2 - p.toReal)) * g₁.inner x v w)) ∧
    (g₁ = g₂ →
      SameSurfacePDN hc horient hp hpTop
          (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric) σ₁
          (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric) σ₂ →
        σ₁ = σ₂) := by
  have hsmooth := reconstructionLinearizedSmoothPremise_of_noncritical hc horient hp hpTop hcover
  have hg₁ := glue_ofIntrinsic_isSmooth hc g₁
  have hg₂ := glue_ofIntrinsic_isSmooth hc g₂
  have hE (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane
      (TangentSpace (𝓡∂ 2) : M → Type)) (σ : M → ℝ) (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ)
      (hσpos : ∀ x, 0 < σ x) :
      ∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric =
          IntrinsicMetric.effectiveMetric g.toContinuousRiemannianMetric p.toReal σ
            hσ.continuous hσpos :=
    ⟨glueSmoothEffectiveMetric g p.toReal σ hσ hσpos,
      glueSmoothEffectiveMetric_toContinuous g p.toReal σ hσ hσpos⟩
  refine ⟨fun hp₂ => ⟨fun hDN => ?_, fun ⟨Φ, hfix, hpt⟩ => ?_⟩, fun hg hDN => ?_⟩
  · obtain ⟨Φ, hfix, -, hiso, -⟩ := reconstruction_theorem_1_3_effectiveConclusion hc horient hp
      hpTop hp₂ hcover root hroot hbd g₁.toContinuousRiemannianMetric
      g₂.toContinuousRiemannianMetric hg₁ hg₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos
      (hwitness _ (hE g₁ σ₁ hσ₁ hσ₁pos)) (htransfer hp₂ _ _ (hE g₁ σ₁ hσ₁ hσ₁pos) (hE g₂ σ₂ hσ₂ hσ₂pos))
      hsmooth hDN
    exact ⟨Φ, hfix, (glue_preserves_effective_iff g₁ g₂ p.toReal σ₁ σ₂ hσ₁.continuous
      hσ₂.continuous hσ₁pos hσ₂pos Φ).mp hiso⟩
  · exact glue_sameSurfacePDN_of_effectiveIsometry c hc horient hcover root hroot hbd hp hpTop hp₂
      _ _ σ₁ σ₂ hσ₁.continuous hσ₂.continuous hσ₁pos hσ₂pos Φ hfix
      ((glue_preserves_effective_iff g₁ g₂ p.toReal σ₁ σ₂ hσ₁.continuous hσ₂.continuous hσ₁pos
        hσ₂pos Φ).mpr hpt)
  · subst hg
    by_cases hp₂ : p = 2
    · have h2 : p.toReal = 2 := by rw [hp₂]; norm_num
      have hlin := mixedQuadraticLinearDNPremise_holds hc horient hcover root hroot p hp hpTop h2
        _ _ hg₁ hg₁ σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos hDN
      exact (weight_eq_iff_sameWeakLinearDN_quadratic hc horient hcover root hroot hbd _ hg₁ σ₁ σ₂
        hσ₁ hσ₂ hσ₁pos hσ₂pos).mp hlin
    · exact (reconstruction_theorem_1_3_weight_eq hc horient hp hpTop hp₂ hcover root hroot hbd
        g₁.toContinuousRiemannianMetric hg₁ σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos
        (hwitness _ (hE g₁ σ₁ hσ₁ hσ₁pos)) (htransfer hp₂ _ _ (hE g₁ σ₁ hσ₁ hσ₁pos)
          (hE g₁ σ₂ hσ₂ hσ₂pos)) hsmooth hDN).2

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- **Theorem 1.3, witness-conditional.** `theorem_1_3_conditional` with the transfer premise
discharged (it is used only for `p ≠ 2`, where the developing adapter applies). -/
theorem theorem_1_3_of_witness
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hwitness : ∀ g : IntrinsicMetric M,
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g) →
      ReconstructionNoncriticalWitnessPremise hc horient hp hpTop g)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ₁ σ₂ : M → ℝ) (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x) :
    (p ≠ 2 →
      (SameSurfacePDN hc horient hp hpTop
          (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric) σ₁
          (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric) σ₂ ↔
        ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
          ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
            σ₂ (Φ x) ^ (2 / (2 - p.toReal)) *
                g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
              σ₁ x ^ (2 / (2 - p.toReal)) * g₁.inner x v w)) ∧
    (g₁ = g₂ →
      SameSurfacePDN hc horient hp hpTop
          (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric) σ₁
          (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric) σ₂ →
        σ₁ = σ₂) := by
  have : Nonempty (SurfaceExtension.Boundary M) := ⟨⟨hbd.some, hbd.some_mem⟩⟩
  obtain ⟨l, K, hK, -, hKo, hRef⟩ :=
    ImmersionGlue.exists_positiveDeveloping_of_orientedAtlas hc horient hcover g₁
  exact theorem_1_3_conditional_guarded c hc horient hcover root hroot hbd hp hpTop hwitness
    (by
      rintro hne _ _ ⟨gs₁, rfl⟩ ⟨gs₂, rfl⟩
      exact reconstructionNoncriticalTransferPremise_of_developing hc horient hp hpTop hne hcover root
        hroot (Manifold.Orientation.mk l) l.boundary (boundaryOrientation_mk l) K hK hKo hRef hbd
        gs₁ gs₂) g₁ g₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos

end PLaplaceGenus

#print axioms PLaplaceGenus.theorem_1_3_conditional_guarded
#print axioms PLaplaceGenus.theorem_1_3_of_witness
