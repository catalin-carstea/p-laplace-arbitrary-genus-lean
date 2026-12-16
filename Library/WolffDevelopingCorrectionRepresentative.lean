import WolffDevelopingGlobalWeakCorrection
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal Manifold ContDiff Topology

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M]

/-- Glue the continuous correction representatives of one compatible H⁴
graph element on the physical inverse sheets. The weak graph identity
gives pointwise agreement on the open physical overlaps. -/
theorem exists_developingCorrection_continuousRepresentative
    (μ : Measure M) {D : Opens M} (hD : Nonempty D)
    (κ : M → E) (hκ : Continuous κ)
    (e : ι → OpenPartialHomeomorph M E)
    (he : ∀ i, EqOn (e i) κ (e i).source)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D)
      (fun i => developingBranchDomain ((e i).subtypeRestr hD)))
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (e i).source)
    (hRead : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → (A.read i x : M) = (e i).symm x)
    (hOverlap : ∀ i j, (A.overlap i j : Set E) = κ '' (Subtype.val '' (A.patch i ∩ A.patch j)))
    (R : ι → E → ℝ) (g : D → ℝ)
    (hCont : ∀ i, ContinuousOn (R i) ((e i).subtypeRestr hD).target)
    (hR : ∀ i, R i =ᵐ[(volume : Measure E).restrict ((e i).subtypeRestr hD).target] g ∘ A.read i) :
    ∃ f : D → ℝ, Continuous f ∧
      (∀ i y, y ∈ A.patch i → f y = R i (κ (y : M))) ∧
      (∀ i x, x ∈ ((e i).subtypeRestr hD).target →
        f (A.read i x) = R i x) := by
  classical
  let Ω i := developingBranchDomain ((e i).subtypeRestr hD)
  have hEq (i j : ι) : EqOn (R i) (R j) (A.overlap i j) := by
    have hi := ae_mono (Measure.restrict_mono_set volume (A.overlap_le_left i j)) (hR i)
    have hj := ae_mono (Measure.restrict_mono_set volume (A.overlap_le_right i j)) (hR j)
    have heq : R i =ᵐ[(volume : Measure E).restrict (A.overlap i j)] R j := by
      filter_upwards [hi, hj, A.read_eq_overlap i j] with x hx hx' hread
      change R i x = g (A.read i x) at hx
      change R j x = g (A.read j x) at hx'
      rw [hx, hx', hread]
    exact Measure.eqOn_open_of_ae_eq heq (A.overlap i j).isOpen
      ((hCont i).mono (A.overlap_le_left i j)) ((hCont j).mono (A.overlap_le_right i j))
  have hCov (y : D) : ∃ i, y ∈ A.patch i := mem_iUnion.mp (A.covers (mem_univ y))
  let f (y : D) := R (hCov y).choose (κ (y : M))
  have hRep (i : ι) (y : D) (hy : y ∈ A.patch i) :
      f y = R i (κ (y : M)) := by
    apply hEq (hCov y).choose i
    rw [hOverlap]
    exact ⟨y, ⟨y, ⟨(hCov y).choose_spec, hy⟩, rfl⟩, rfl⟩
  have hTarget (i : ι) (y : D) (hy : y ∈ A.patch i) : κ (y : M) ∈ Ω i := by
    have hy' : y ∈ ((e i).subtypeRestr hD).source := by
      rw [OpenPartialHomeomorph.subtypeRestr_source, ← hPatch]
      exact hy
    have ht := ((e i).subtypeRestr hD).map_source hy'
    change e i (y : M) ∈ Ω i at ht
    have hys : y ∈ Subtype.val ⁻¹' (e i).source := hPatch i ▸ hy
    rw [he i hys] at ht
    exact ht
  refine ⟨f, ?_, hRep, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨i, hi⟩ := hCov y
    have hopen : IsOpen (A.patch i) := by
      rw [hPatch]
      exact (e i).open_source.preimage continuous_subtype_val
    have hcont : ContinuousOn (fun z : D => R i (κ z)) (A.patch i) :=
      (hCont i).comp (hκ.comp continuous_subtype_val).continuousOn (hTarget i)
    exact ((hcont.congr (fun z hz => hRep i z hz)).continuousAt (hopen.mem_nhds hi))
  · intro i x hx
    have hM : (A.read i x : M) ∈ (e i).source := hRead i x hx ▸ (e i).map_target
      (by
        have ht := hx
        rw [developingBranch_subtypeRestr_target] at ht
        exact ht.1)
    have hK : κ (A.read i x : M) = x := by
      rw [← he i hM, hRead i x hx, (e i).right_inv]
      have ht := hx
      rw [developingBranch_subtypeRestr_target] at ht
      exact ht.1
    have hym : A.read i x ∈ Subtype.val ⁻¹' (e i).source := hM
    rw [hRep i (A.read i x) ((hPatch i).symm ▸ hym), hK]

#print axioms exists_developingCorrection_continuousRepresentative
end PLaplaceGenus.Wolff
