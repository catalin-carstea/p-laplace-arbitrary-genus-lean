import ReconstructionLocalWitness
import SurfaceFlatInducedMetric
import Proof.Glue.ImmersionConformal
import Proof.Glue.Theorem12Bridge

/-!
# The noncritical witness premise from the GN conformal phase

`reconstructionNoncriticalWitnessPremise_of_conformalPhase` fed with
`ImmersionGlue.exists_conformalPhase_of_orientedAtlas`, for every smooth metric.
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
/-- **The witness premise for every smooth metric.** -/
theorem witnessPremise_of_orientedAtlas
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) :
    ∀ g : IntrinsicMetric M,
      (∃ gs : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type),
        gs.toContinuousRiemannianMetric = g) →
      ReconstructionNoncriticalWitnessPremise hc horient hp hpTop g := by
  rintro _ ⟨gs, rfl⟩
  have : Nonempty (SurfaceExtension.Boundary M) := ⟨⟨hbd.some, hbd.some_mem⟩⟩
  obtain ⟨d⟩ := SurfaceExtension.nonempty_data (M := M)
  obtain ⟨U, hU, κ, lf, hκ, hImm, hlf, hK, hJac, hConf⟩ :=
    ImmersionGlue.exists_conformalPhase_of_orientedAtlas hc horient hcover gs d
  refine reconstructionNoncriticalWitnessPremise_of_conformalPhase hc horient hp hpTop hcover d U
    hU κ hκ hImm lf hlf gs (fun i q hq => ?_) hConf
  rw [surfaceDevelopingJacobian_eq_fderiv _ hK (c i) (hc i) hq,
    ImmersionGlue.det_euclideanJacobian]
  exact hJac i q hq

end PLaplaceGenus

#print axioms PLaplaceGenus.witnessPremise_of_orientedAtlas
