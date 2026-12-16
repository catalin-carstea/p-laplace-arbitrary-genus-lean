import Proof.Glue.Glue11
import Proof.Glue.ReconstructionLocalTransfer
import Proof.Glue.ImmersionDeveloping

/-!
# Theorem 1.1, conditional only on the noncritical witness

The transfer hypothesis `htransfer` of `theorem_1_1_conditional` is discharged by
`reconstructionNoncriticalTransferPremise_of_developing` with the GN developing data; only the
witness premise (Theorem 1.2 on `M`, blocked on the Wolff layer) remains.
-/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

/-- **Theorem 1.1, witness-conditional.** -/
theorem theorem_1_1_of_witness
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
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type)) :
    SameSurfacePDN hc horient hp hpTop
        (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric) (fun _ => 1)
        (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric) (fun _ => 1) ↔
      ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
        SurfaceOrientationPreserving c Φ ∧
        ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
          g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
            g₁.inner x v w := by
  have : Nonempty (SurfaceExtension.Boundary M) := ⟨⟨hbd.some, hbd.some_mem⟩⟩
  obtain ⟨l, K, hK, -, hKo, hRef⟩ :=
    ImmersionGlue.exists_positiveDeveloping_of_orientedAtlas hc horient hcover g₁
  refine theorem_1_1_conditional c hc horient hcover root hroot hbd hp hpTop hp₂ hwitness ?_ g₁ g₂
  rintro _ _ ⟨gs₁, rfl⟩ ⟨gs₂, rfl⟩
  exact reconstructionNoncriticalTransferPremise_of_developing hc horient hp hpTop hp₂ hcover root
    hroot (Manifold.Orientation.mk l) l.boundary (boundaryOrientation_mk l) K hK hKo hRef hbd
    gs₁ gs₂

end PLaplaceGenus

#print axioms PLaplaceGenus.theorem_1_1_of_witness
