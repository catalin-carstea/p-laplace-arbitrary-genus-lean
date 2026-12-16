import SobolevOverlap

open MeasureTheory Set TauCeti TopologicalSpace
open Matrix
open scoped ENNReal

namespace PLaplaceGenus

/-- Open chart domains together with their pairwise overlap data, as obtained
from a surface atlas. -/
structure SobolevChartFamily (ι : Type*) where
  domain : ι → Opens ChartPlane
  overlapSource : ι → ι → Opens ChartPlane
  overlapTarget : ι → ι → Opens ChartPlane
  source_le : ∀ i j, overlapSource i j ≤ domain i
  target_le : ∀ i j, overlapTarget i j ≤ domain j
  transition : ∀ i j, OrientedChartOverlap (overlapSource i j) (overlapTarget i j)

namespace SobolevChartFamily

variable {ι : Type*} (atlas : SobolevChartFamily ι)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Sobolev product before imposing agreement on overlaps. -/
abbrev Sections := ∀ i : ι, W1p volume (atlas.domain i) p

/-- Compare both representatives in the source coordinates of an overlap. -/
noncomputable def overlapDifference (hp_top : p ≠ ∞) (i j : ι) :
    (atlas.Sections (p := p)) →L[ℝ] W1p volume (atlas.overlapSource i j) p :=
  (W1p.restrictL (atlas.source_le i j)).comp (ContinuousLinearMap.proj i) -
    ((atlas.transition i j).pullback hp_top).comp
      ((W1p.restrictL (atlas.target_le i j)).comp (ContinuousLinearMap.proj j))

/-- The compatible local representatives form a linear subspace. -/
noncomputable def compatibleSubmodule (hp_top : p ≠ ∞) : Submodule ℝ (atlas.Sections (p := p)) :=
  ⨅ i : ι, ⨅ j : ι, (atlas.overlapDifference hp_top i j).ker

theorem mem_compatibleSubmodule (hp_top : p ≠ ∞) (u : atlas.Sections (p := p)) :
    u ∈ atlas.compatibleSubmodule hp_top ↔
      ∀ i j, W1p.restrictL (atlas.source_le i j) (u i) =
        (atlas.transition i j).pullback hp_top (W1p.restrictL (atlas.target_le i j) (u j)) := by
  simp [compatibleSubmodule, overlapDifference, sub_eq_zero]

theorem isClosed_compatibleSubmodule (hp_top : p ≠ ∞) :
    IsClosed (atlas.compatibleSubmodule hp_top : Set (atlas.Sections (p := p))) := by
  have hset : (atlas.compatibleSubmodule hp_top : Set (atlas.Sections (p := p))) =
      ⋂ i : ι, ⋂ j : ι, {u | atlas.overlapDifference hp_top i j u = 0} := by
    ext u
    simp [compatibleSubmodule]
  rw [hset]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (atlas.overlapDifference hp_top i j).continuous continuous_const

/-- In a finite family, the closed space of compatible local Sobolev
representatives is complete in the product Sobolev norm. -/
theorem completeSpace_compatibleSubmodule [Fintype ι] (hp_top : p ≠ ∞) :
    CompleteSpace (atlas.compatibleSubmodule hp_top) :=
  (atlas.isClosed_compatibleSubmodule hp_top).completeSpace_coe

/-- The energy computed from compatible representatives agrees on their
overlap, for the two coordinate descriptions of the same coefficients. -/
theorem energy_overlap_of_compatible (hp_top : p ≠ ∞)
    (u : atlas.Sections (p := p)) (hu : u ∈ atlas.compatibleSubmodule hp_top)
    (i j : ι) (G G' : ChartPlane → Mat₂) (σ σ' : ChartPlane → ℝ) :
    let φ := atlas.transition i j
    (∀ᵐ x ∂volume.restrict (atlas.overlapSource i j : Set ChartPlane),
      G' (φ.toFun x) = (φ.jacobianMatrix x)⁻¹ᵀ * G x * (φ.jacobianMatrix x)⁻¹) →
    (∀ᵐ x ∂volume.restrict (atlas.overlapSource i j : Set ChartPlane), σ' (φ.toFun x) = σ x) →
    (∫ y in (atlas.overlapTarget i j : Set ChartPlane),
      σ' y * (energyDensity p.toReal (G' y)
        (WithLp.ofLp (W1p.gradient (W1p.restrictL (atlas.target_le i j) (u j)) y)) /
        p.toReal)) =
      ∫ x in (atlas.overlapSource i j : Set ChartPlane), σ x *
        (energyDensity p.toReal (G x)
          (WithLp.ofLp (W1p.gradient (W1p.restrictL (atlas.source_le i j) (u i)) x)) /
          p.toReal) := by
  intro φ hG hσ
  rw [(atlas.mem_compatibleSubmodule hp_top u).1 hu i j]
  exact φ.energy_overlap hp_top (W1p.restrictL (atlas.target_le i j) (u j)) G G' σ σ' hG hσ

/-- Compatible sections have equal values almost everywhere in the source
coordinates of each overlap. -/
theorem value_overlap_of_compatible (hp_top : p ≠ ∞)
    (u : atlas.Sections (p := p)) (hu : u ∈ atlas.compatibleSubmodule hp_top)
    (i j : ι) :
    ∀ᵐ x ∂volume.restrict (atlas.overlapSource i j : Set ChartPlane),
      W1p.value (u i) x = W1p.value (u j) ((atlas.transition i j).toFun x) := by
  have hsource := W1p.value_restrictL_ae (atlas.source_le i j) (u i)
  rw [(atlas.mem_compatibleSubmodule hp_top u).1 hu i j] at hsource
  exact hsource.symm.trans
    ((atlas.transition i j).value_pullback_restrictL_ae hp_top (atlas.target_le i j) (u j))

/-- Agreement of local values in the overlap coordinates implies Sobolev compatibility. -/
theorem mem_compatibleSubmodule_of_value_overlap (hp_top : p ≠ ∞)
    (u : atlas.Sections (p := p))
    (h : ∀ i j, ∀ᵐ x ∂volume.restrict (atlas.overlapSource i j : Set ChartPlane),
      W1p.value (u i) x = W1p.value (u j) ((atlas.transition i j).toFun x)) :
    u ∈ atlas.compatibleSubmodule hp_top := by
  apply (atlas.mem_compatibleSubmodule hp_top u).2
  intro i j
  apply W1p.ext_value
  apply Lp.ext
  filter_upwards [W1p.value_restrictL_ae (atlas.source_le i j) (u i),
    (atlas.transition i j).value_pullback_restrictL_ae hp_top (atlas.target_le i j) (u j),
    h i j] with x hsource htarget hoverlap
  exact hsource.trans (hoverlap.trans htarget.symm)

end SobolevChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.SobolevChartFamily.completeSpace_compatibleSubmodule

#print axioms PLaplaceGenus.SobolevChartFamily.energy_overlap_of_compatible

#print axioms PLaplaceGenus.SobolevChartFamily.value_overlap_of_compatible

#print axioms PLaplaceGenus.SobolevChartFamily.mem_compatibleSubmodule_of_value_overlap
