import MathlibOnly.SurfaceSobolev
import MathlibOnly.SobolevEquivalence
import MathlibOnly.NoncriticalEquivalence
import SurfaceSobolevAtlas

noncomputable section

open MeasureTheory Set
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  (c : ι → RelativelyCompactSurfaceChart M) {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ z ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source z).det)
  (hpTop : p ≠ ⊤)

abbrev releasedAtlas :=
  PLaplaceGenus.RelativelyCompactSurfaceChart.toSobolevChartFamily
    (fun i ↦ (c i).toReleased) hc horient

abbrev ReleasedSections :=
  (releasedAtlas c hc horient).compatibleSubmodule (p := p) hpTop


/-- Each compatible family determines the same array of released chart Sobolev jets. -/
def toReleasedSections (J : {J : LocalJets c p // CompatibleJets c J}) :
    ReleasedSections c hc horient hpTop := by
  let sections : (releasedAtlas c hc horient).Sections (p := p) :=
    fun i ↦ ⟨J.1 i, (isSobolevJet_iff (J.1 i)).mp (J.2.1 i)⟩
  exact ⟨sections, (releasedAtlas c hc horient).mem_compatibleSubmodule_of_value_overlap
    hpTop sections J.2.2⟩

/-- Read the array of jets of a released compatible section. -/
def fromReleasedSections (J : ReleasedSections c hc horient hpTop) :
    {J : LocalJets c p // CompatibleJets c J} :=
  ⟨fun i ↦ (J.1 i).1, ⟨fun i ↦ (isSobolevJet_iff (J.1 i).1).mpr (J.1 i).2,
    (releasedAtlas c hc horient).value_overlap_of_compatible hpTop J.1 J.2⟩⟩

/-- In both directions the underlying value-gradient jet is identical on every chart. -/
def compatibleJetsEquiv :
    {J : LocalJets c p // CompatibleJets c J} ≃ ReleasedSections c hc horient hpTop where
  toFun := toReleasedSections c hc horient hpTop
  invFun := fromReleasedSections c hc horient hpTop
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ Subtype.ext rfl)

end PLaplaceGenus.MathlibOnly
