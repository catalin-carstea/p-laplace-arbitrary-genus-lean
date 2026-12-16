import Proof.Glue.G17InvFamily
import Proof.Glue.G17InvMetric

/-!
# G17InvEnergy

The reduced energies of the same family in two presentations agree.
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace PLaplaceGenus.Invariance17
open RelativelyCompactSurfaceChart Transport17
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2

variable {M ι : Type} [top : TopologicalSpace M] [T2Space M] [Fintype ι] {a b : ChartedSpace H M}
  [ha : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top a] [hb : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top b]

local notation "Max(" cs ")" => @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M top cs
/-! ## The reduced energies agree -/

theorem energy_eq [CompactSpace M] (hMax : Max(a) = Max(b))
    (c : ι → RelativelyCompactSurfaceChart M)
    (hca : ∀ i, (c i).chart ∈ @atlas H _ M top a) (hcb : ∀ i, (c i).chart ∈ @atlas H _ M top b)
    (horient : @OrientedFamily M ι top a c) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpTop : p ≠ ⊤)
    (g : letI := a; letI := ha
      ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (σ : M → ℝ) (ρ : letI := a; SmoothPartitionOfUnity ι HS M univ)
    (hρ : letI := a; ρ.IsSubordinate (fun i => (c i).source))
    (hρ' : letI := b; (transportPartition hMax ρ).IsSubordinate (fun i => (c i).source))
    (f : letI := a; letI := ha; BoundaryTraceSpace (p := p) c hca) :
    (letI := a; letI := ha; surfaceReducedEnergy hp hpTop c hca horient
      (SurfaceMetricInCharts.ofIntrinsic c hca g.toContinuousRiemannianMetric) σ ρ hρ f) =
    (letI := b; letI := hb; surfaceReducedEnergy hp hpTop c hcb horient
      (SurfaceMetricInCharts.ofIntrinsic c hcb
        (@surfaceAtlasMetric M top a b ha hb hMax g).toContinuousRiemannianMetric) σ
      (transportPartition hMax ρ) hρ' f) := by
  have hint := interior_eq hMax
  show sInf (_ '' _) = sInf (_ '' _)
  congr 1
  ext s
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v.1, (mem_compat_iff hint c hca hcb horient hpTop v.1).1 v.2⟩, hv,
      (bulk_eq hMax c hca hcb horient hpTop g σ ρ hρ hρ' v.1 v.2 _).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v.1, (mem_compat_iff hint c hca hcb horient hpTop v.1).2 v.2⟩, hv,
      bulk_eq hMax c hca hcb horient hpTop g σ ρ hρ hρ' v.1 _ v.2⟩

end PLaplaceGenus.Invariance17
