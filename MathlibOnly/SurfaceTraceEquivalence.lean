import MathlibOnly.SurfaceEnergy
import MathlibOnly.SurfaceSobolevEquivalence
import SurfaceZeroTrace

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

open Set
open scoped ContDiff ENNReal Manifold

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι] [CompactSpace M]
  (c : ι → RelativelyCompactSurfaceChart M) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ z ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source z).det)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (hp : 1 < p) (hpTop : p ≠ ⊤)

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "c₀" => (fun i ↦ RelativelyCompactSurfaceChart.toReleased (c i))
local notation "V" => ReleasedSections (p := p) c hc horient hpTop
local notation "T" => PLaplaceGenus.RelativelyCompactSurfaceChart.surfaceBoundaryTraceL c₀ hc horient hp hpTop

/-- Every released section sits in the finite product of the same local jets. -/
def sectionJets (u : V) : LocalJets c p :=
  (fromReleasedSections c hc horient hpTop u).1

theorem compatible_sectionJets (u : V) :
    CompatibleJets c (sectionJets c hc horient hpTop u) :=
  (fromReleasedSections c hc horient hpTop u).2

theorem sectionJets_toReleased (u : {J : LocalJets c p // CompatibleJets c J}) :
    sectionJets c hc horient hpTop (toReleasedSections c hc horient hpTop u) = u.1 := rfl

theorem isometry_sectionJets : Isometry (sectionJets (p := p) c hc horient hpTop) := by
  apply Isometry.of_dist_eq
  intro u v
  rw [dist_eq_norm, dist_eq_norm]
  rfl

theorem smoothInterior_image :
    sectionJets (p := p) c hc horient hpTop ''
      {u : V | PLaplaceGenus.RelativelyCompactSurfaceChart.IsSmoothInteriorSection c₀ hc horient hpTop u} =
      {J : LocalJets c p | SmoothInteriorJets c J} := by
  ext J
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨compatible_sectionJets c hc horient hpTop u, hu⟩
  · intro h
    exact ⟨toReleasedSections c hc horient hpTop ⟨J, h.1⟩, h.2, rfl⟩

include hcover in
theorem sameTrace_iff (u v : V) :
    SameTrace c (sectionJets c hc horient hpTop u) (sectionJets c hc horient hpTop v) ↔ T u = T v := by
  have hzero := PLaplaceGenus.RelativelyCompactSurfaceChart.ker_surfaceBoundaryTraceL_eq_closure_smoothInteriorSection
    c₀ hc horient hcover hp hpTop
  have hi := (isometry_sectionJets (p := p) c hc horient hpTop).isEmbedding
  change sectionJets c hc horient hpTop (u - v) ∈ closure _ ↔ _
  rw [← smoothInterior_image c hc horient hpTop, ← Set.mem_preimage,
    ← hi.closure_eq_preimage_closure_image, ← hzero]
  change T (u - v) = 0 ↔ T u = T v
  rw [map_sub, sub_eq_zero]

end PLaplaceGenus.MathlibOnly
