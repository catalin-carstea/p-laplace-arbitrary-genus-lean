import Proof.Glue.GlueMixed

/-!
# Theorems A.1, 1.1 (conditional) and 1.6 (conditional)

The statements are those of the reference draft (`REFERENCE-DRAFT.lean`). The conditional
versions of 1.1 and 1.6 add only the following leading hypotheses (quantified over smooth
metrics, i.e. continuous versions of `ContMDiffRiemannianMetric`s):

* `hwitness`: `ReconstructionNoncriticalWitnessPremise` (Theorem 1.2 read on `M`);
* `htransfer`: `ReconstructionNoncriticalTransferPremise` (1.1);
* `hresponse_transfer`: `ReconstructionResponseTransferPremise` (1.6).

All smoothness premises are discharged (`reconstructionLinearizedSmoothPremise_of_noncritical`)
and no saturation hypothesis is used (`ReconstructionCallersAnyAtlas`). The converse of 1.1 is
proved for every admissible family (`glue_sameSurfacePDN_unit_of_isometry`).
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

/-! ## Theorem A.1 (`th:HS`) -/

/-- **Theorem A.1.**  For smooth positive symmetric conductivity densities `C₁, C₂`, the
weak linear Dirichlet-to-Neumann maps coincide if and only if a smooth diffeomorphism fixing
`∂M` pointwise pulls `C₂` back to `C₁`. -/
theorem Glue.theorem_A_1
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c) :
    SameWeakLinearDN hc horient C₁ C₂ ↔
      ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
        SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ :=
  linearGaugeEquivalence hc horient hcover root hroot hbd C₁ C₂ h₁ h₂

/-! ## Theorem 1.1 (`th:main`), conditional on the noncritical witness and transfer -/

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- **Theorem 1.1 (conditional).** The draft statement of Theorem 1.1, with the noncritical
witness (Theorem 1.2 on `M`) and the transfer of noncriticality as leading hypotheses for smooth
metrics. -/
theorem theorem_1_1_conditional
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) (hp₂ : p ≠ 2)
    (hwitness : ∀ g : IntrinsicMetric M,
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g) →
      ReconstructionNoncriticalWitnessPremise hc horient hp hpTop g)
    (htransfer : ∀ g₁ g₂ : IntrinsicMetric M,
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g₁) →
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g₂) →
      ReconstructionNoncriticalTransferPremise hc horient hp hpTop g₁ g₂)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type)) :
    SameSurfacePDN hc horient hp hpTop
        (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric) (fun _ => 1)
        (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric) (fun _ => 1) ↔
      ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
        SurfaceOrientationPreserving c Φ ∧
        ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
          g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
            g₁.inner x v w := by
  constructor
  · intro hDN
    obtain ⟨Φ, hfix, hor, hiso, -⟩ := reconstruction_theorem_1_1_inverse_anyAtlas hc horient hp
      hpTop hp₂ hcover root hroot hbd g₁.toContinuousRiemannianMetric
      g₂.toContinuousRiemannianMetric (glue_ofIntrinsic_isSmooth hc g₁)
      (glue_ofIntrinsic_isSmooth hc g₂) (hwitness _ ⟨g₁, rfl⟩)
      (htransfer _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩)
      (reconstructionLinearizedSmoothPremise_of_noncritical hc horient hp hpTop hcover) hDN
    exact ⟨Φ, hfix, hor, (glue_preserves_iff g₁ g₂ Φ).mp hiso⟩
  · rintro ⟨Φ, hfix, -, hiso⟩
    exact glue_sameSurfacePDN_unit_of_isometry c hc horient hcover root hroot hbd hp hpTop _ _ Φ
      hfix ((glue_preserves_iff g₁ g₂ Φ).mpr hiso)

/-! ## Theorem 1.6 (`th:response`), conditional on the response transfer -/

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- **Theorem 1.6 (conditional).** The draft statement of Theorem 1.6, with the response
transfer of noncriticality as a leading hypothesis for smooth metrics. -/
theorem theorem_1_6_conditional
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) (hp₂ : p ≠ 2)
    (hresponse_transfer : ∀ g₁ g₂ : IntrinsicMetric M,
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g₁) →
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g₂) →
      ReconstructionResponseTransferPremise hc horient hp hpTop g₁ g₂)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (f : BoundaryTraceSpace (p := p) c hc)
    (hf : f ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp)
    (hnoncritical : ∃ (u : SobolevChartFamily.compatibleSubmodule (p := p)
        (toSobolevChartFamily c hc horient) hpTop) (F : M → ℝ),
      surfaceBoundaryTraceL c hc horient hp hpTop u = f ∧
      ReconstructionWeakSolution hc horient hp hpTop g₁.toContinuousRiemannianMetric ρ hρ u ∧
      ReconstructionNoncriticalRep hc horient hpTop u F)
    (hresponse : ReconstructionSameResponses hc horient hp hpTop
      g₁.toContinuousRiemannianMetric g₂.toContinuousRiemannianMetric ρ hρ f) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
        g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
          g₁.inner x v w := by
  obtain ⟨u, F, hTu, hw, hr⟩ := hnoncritical
  have hs : surfaceBoundaryTraceL c hc horient hp hpTop u ∈
      smoothSurfaceTraceSubmodule c hc horient hpTop hp := by
    rw [hTu]; exact hf
  have hresp : ReconstructionSameResponses hc horient hp hpTop
      g₁.toContinuousRiemannianMetric g₂.toContinuousRiemannianMetric ρ hρ
      (surfaceBoundaryTraceL c hc horient hp hpTop u) := by
    rw [hTu]; exact hresponse
  obtain ⟨Φ, hfix, -, hiso, -⟩ := reconstruction_theorem_1_6_anyAtlas hc horient hp hpTop hp₂
    hcover root hroot hbd g₁.toContinuousRiemannianMetric g₂.toContinuousRiemannianMetric
    (glue_ofIntrinsic_isSmooth hc g₁) (glue_ofIntrinsic_isSmooth hc g₂)
    (hresponse_transfer _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩)
    (reconstructionLinearizedSmoothPremise_of_noncritical hc horient hp hpTop hcover)
    ρ hρ u F hs hw hr hresp
  exact ⟨Φ, hfix, (glue_preserves_iff g₁ g₂ Φ).mp hiso⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.Glue.theorem_A_1
#print axioms PLaplaceGenus.theorem_1_1_conditional
#print axioms PLaplaceGenus.theorem_1_6_conditional
