import Proof.Glue.Glue11
import Proof.Glue.ReconstructionLocalTransfer
import Proof.Glue.ImmersionDeveloping

/-!
# Theorem 1.6, unconditional

The response-transfer hypothesis of `theorem_1_6_conditional` is discharged for every pair of
smooth metrics by `reconstructionResponseTransferPremise_of_developing`, fed with the developing
data of `ImmersionGlue.exists_positiveDeveloping_of_orientedAtlas` (the GN immersion of the
punctured double restricted to the front copy of `M`, normalised to positive chart Jacobians,
and the orientation of `M` it induces). The statement is character-identical to the reference.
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

/-- **Theorem 1.6.**  Let `p ≠ 2` and let `f` be a smooth trace whose (unweighted) solution for
`g₁` is noncritical on `M`: it has a `C¹` representative with nowhere vanishing differential,
boundary included.  If for every smooth real direction `k` the symmetric second responses
`lim_{t→0} (E_j(f+tk) + E_j(f-tk) - 2E_j(f))/t²` of the two reduced energies exist and agree,
then `Φ^* g₂ = g₁` for a smooth diffeomorphism `Φ` fixing `∂M` pointwise. -/
theorem Glue.theorem_1_6
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) (hp₂ : p ≠ 2)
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
  have : Nonempty (SurfaceExtension.Boundary M) := ⟨⟨hbd.some, hbd.some_mem⟩⟩
  obtain ⟨l, K, hK, -, hKo, hRef⟩ :=
    ImmersionGlue.exists_positiveDeveloping_of_orientedAtlas hc horient hcover g₁
  refine theorem_1_6_conditional c hc horient hcover root hroot hbd hp hpTop hp₂ ?_
    g₁ g₂ ρ hρ f hf hnoncritical hresponse
  rintro _ _ ⟨gs₁, rfl⟩ ⟨gs₂, rfl⟩
  exact reconstructionResponseTransferPremise_of_developing hc horient hp hpTop hp₂ hcover root
    hroot (Manifold.Orientation.mk l) l.boundary (boundaryOrientation_mk l) K hK hKo hRef hbd
    gs₁ gs₂

end PLaplaceGenus

#print axioms PLaplaceGenus.Glue.theorem_1_6
