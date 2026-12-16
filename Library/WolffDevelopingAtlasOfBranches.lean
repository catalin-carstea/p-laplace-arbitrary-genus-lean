import WolffDevelopingScalarAtlas
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Dynamics.Ergodic.MeasurePreserving

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M]

def developingBranchDomain (e : OpenPartialHomeomorph M E) : Opens E :=
  ⟨e.target, e.open_target⟩

/-- Only points whose first inverse belongs to the second physical
sheet are in this overlap. -/
def developingBranchOverlap (e f : OpenPartialHomeomorph M E) : Opens E :=
  ⟨e.target ∩ e.symm ⁻¹' f.source, e.isOpen_inter_preimage_symm f.open_source⟩

theorem developingBranchOverlap_eq_image
    (κ : M → E) (e f : OpenPartialHomeomorph M E) (he : EqOn e κ e.source) :
    (developingBranchOverlap e f : Set E) = κ '' (e.source ∩ f.source) := by
  ext q
  constructor
  · intro hq
    exact ⟨e.symm q, ⟨e.map_target hq.1, hq.2⟩,
      (he (e.map_target hq.1)).symm.trans (e.right_inv hq.1)⟩
  · rintro ⟨x, ⟨hxe, hxf⟩, rfl⟩
    change κ x ∈ e.target ∩ e.symm ⁻¹' f.source
    rw [← he hxe]
    exact ⟨e.map_source hxe, by simpa only [mem_preimage, e.left_inv hxe]⟩

/-- A measurable total representative of the inverse on its target. -/
def developingBranchRead [Nonempty M] (e : OpenPartialHomeomorph M E) : E → M :=
  open Classical in e.target.piecewise e.symm (fun _ => Classical.choice ‹Nonempty M›)

theorem developingBranchRead_eq [Nonempty M] (e : OpenPartialHomeomorph M E) {q : E}
    (hq : q ∈ e.target) : developingBranchRead e q = e.symm q := by
  classical
  exact piecewise_eq_of_mem _ _ _ hq

theorem measurable_developingBranchRead [Nonempty M] [MeasurableSpace M] [BorelSpace M]
    (e : OpenPartialHomeomorph M E) : Measurable (developingBranchRead e) := by
  classical
  exact e.continuousOn_invFun.measurable_piecewise continuousOn_const e.open_target.measurableSet

theorem measurePreserving_developingBranchRead [Nonempty M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} (e : OpenPartialHomeomorph M E)
    (hArea : Measure.map e.symm ((volume : Measure E).restrict e.target) = μ.restrict e.source) :
    MeasurePreserving (developingBranchRead e) ((volume : Measure E).restrict e.target)
      (μ.restrict e.source) := by
  refine ⟨measurable_developingBranchRead e, ?_⟩
  refine (Measure.map_congr ?_).trans hArea
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with q hq
  exact developingBranchRead_eq e hq

/-- Construct a developing atlas from actual open inverse sheets.
Single-sheet area transport also gives the measure on every physical
intersection. -/
def developingScalarAtlas_of_branches
    [Nonempty M] [MeasurableSpace M] [BorelSpace M] {ι : Type*} {μ : Measure M}
    (κ : M → E) (hκ : Measurable κ)
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (hcover : (univ : Set M) ⊆ ⋃ i, (e i).source)
    (hArea : ∀ i, Measure.map (e i).symm ((volume : Measure E).restrict (e i).target) =
      μ.restrict (e i).source) :
    DevelopingScalarAtlas μ (fun i => developingBranchDomain (e i)) where
  patch i := (e i).source
  measurable_patch i := (e i).open_source.measurableSet
  covers := hcover
  read i := developingBranchRead (e i)
  plane := κ
  measurable_plane := hκ
  chartMeasure i := measurePreserving_developingBranchRead (e i) (hArea i)
  inverse_ae i := by
    filter_upwards [ae_restrict_mem (e i).open_target.measurableSet] with q hq
    change κ (developingBranchRead (e i) q) = q
    rw [developingBranchRead_eq _ hq]
    exact ((he i) ((e i).map_target hq)).symm.trans ((e i).right_inv hq)
  overlap i j := developingBranchOverlap (e i) (e j)
  overlap_le_left _ _ := inter_subset_left
  overlap_le_right i j := by
    intro q hq
    change q ∈ (e i).target ∩ (e i).symm ⁻¹' (e j).source at hq
    have h : (e j) ((e i).symm q) = q :=
      (he j hq.2).trans ((he i ((e i).map_target hq.1)).symm.trans ((e i).right_inv hq.1))
    rw [← h]
    exact (e j).map_source hq.2
  read_eq_overlap i j := by
    filter_upwards [ae_restrict_mem (developingBranchOverlap (e i) (e j)).isOpen.measurableSet]
      with q hq
    change q ∈ (e i).target ∩ (e i).symm ⁻¹' (e j).source at hq
    have h : (e j) ((e i).symm q) = q :=
      (he j hq.2).trans ((he i ((e i).map_target hq.1)).symm.trans ((e i).right_inv hq.1))
    rw [developingBranchRead_eq _ hq.1, developingBranchRead_eq _ (h ▸ (e j).map_source hq.2)]
    exact ((e j).left_inv hq.2).symm.trans (congrArg (e j).symm h)
  overlapMeasure i j := by
    have hPres := measurePreserving_developingBranchRead (e i) (hArea i)
    have hm := hPres.restrict_preimage (e j).open_source.measurableSet
    rw [Measure.restrict_restrict (e j).open_source.measurableSet,
      Measure.restrict_restrict ((e j).open_source.measurableSet.preimage hPres.measurable)] at hm
    have hs : developingBranchRead (e i) ⁻¹' (e j).source ∩ (e i).target =
        (developingBranchOverlap (e i) (e j) : Set E) := by
      ext q
      constructor
      · intro hq
        refine ⟨hq.2, ?_⟩
        change (e i).symm q ∈ (e j).source
        rw [← developingBranchRead_eq (e i) hq.2]
        exact hq.1
      · intro hq
        refine ⟨?_, hq.1⟩
        change developingBranchRead (e i) q ∈ (e j).source
        rw [developingBranchRead_eq (e i) hq.1]
        exact hq.2
    rw [hs, inter_comm] at hm
    exact hm

#print axioms developingBranchOverlap_eq_image
#print axioms developingScalarAtlas_of_branches
end PLaplaceGenus.Wolff
