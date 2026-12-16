import WolffDevelopingAtlasOfBranches
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The intrinsic measure on the open subdomain is the ambient adapted
area restricted along the measurable subtype embedding. -/
def developingSubdomainMeasure (μ : Measure M) (D : Opens M) : Measure D :=
  Measure.comap (Subtype.val : D → M) μ

theorem map_developingSubdomainMeasure_restrict (μ : Measure M) (D : Opens M)
    {s : Set M} (hs : MeasurableSet s) :
    Measure.map (Subtype.val : D → M) ((developingSubdomainMeasure μ D).restrict (Subtype.val ⁻¹' s)) =
      μ.restrict ((D : Set M) ∩ s) := by
  have hMap : Measure.map (Subtype.val : D → M) (developingSubdomainMeasure μ D) =
      μ.restrict (D : Set M) := map_comap_subtype_coe D.isOpen.measurableSet μ
  rw [← Measure.restrict_map measurable_subtype_coe hs, hMap, Measure.restrict_restrict hs, inter_comm]

omit [MeasurableSpace M] [BorelSpace M] in
theorem developingBranch_subtypeRestr_target
    (e : OpenPartialHomeomorph M E) {D : Opens M} (hD : Nonempty D) :
    (e.subtypeRestr hD).target = e.target ∩ e.symm ⁻¹' (D : Set M) := by
  rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
    Opens.openPartialHomeomorphSubtypeCoe_target]

omit [MeasurableSpace M] [BorelSpace M] in
theorem developingBranch_subtypeRestr_inv
    (e : OpenPartialHomeomorph M E) {D : Opens M} (hD : Nonempty D)
    {q : E} (hq : q ∈ (e.subtypeRestr hD).target) :
    ((e.subtypeRestr hD).symm q : M) = e.symm q := by
  have hm := (e.subtypeRestr hD).map_target hq
  rw [OpenPartialHomeomorph.subtypeRestr_source] at hm
  have hr := (e.subtypeRestr hD).right_inv hq
  change e ((e.subtypeRestr hD).symm q : M) = q at hr
  exact (e.left_inv hm).symm.trans (congrArg e.symm hr)

/-- Restrict an exact ambient area read to an open subdomain. The same
inverse branch transports the restricted physical measure. -/
theorem map_developingBranch_subtypeRestr (μ : Measure M)
    (e : OpenPartialHomeomorph M E) {D : Opens M} (hD : Nonempty D)
    (hArea : Measure.map e.symm ((volume : Measure E).restrict e.target) = μ.restrict e.source) :
    Measure.map (e.subtypeRestr hD).symm ((volume : Measure E).restrict (e.subtypeRestr hD).target) =
      (developingSubdomainMeasure μ D).restrict (e.subtypeRestr hD).source := by
  let f := e.subtypeRestr hD
  let ν := (volume : Measure E).restrict f.target
  have hm : AEMeasurable f.symm ν := f.continuousOn_invFun.aemeasurable f.open_target.measurableSet
  have hAreaD : Measure.map e.symm ν = μ.restrict ((D : Set M) ∩ e.source) := by
    have hae : AEMeasurable e.symm ((volume : Measure E).restrict e.target) :=
      e.continuousOn_invFun.aemeasurable e.open_target.measurableSet
    have hMap := Measure.restrict_map_of_aemeasurable hae D.isOpen.measurableSet
    have hpre : NullMeasurableSet (e.symm ⁻¹' (D : Set M)) ((volume : Measure E).restrict e.target) :=
      hae.nullMeasurableSet_preimage D.isOpen.measurableSet
    rw [hArea, Measure.restrict_restrict D.isOpen.measurableSet, Measure.restrict_restrict₀ hpre] at hMap
    change Measure.map e.symm ((volume : Measure E).restrict f.target) = μ.restrict ((D : Set M) ∩ e.source)
    rw [show f.target = e.target ∩ e.symm ⁻¹' (D : Set M) from developingBranch_subtypeRestr_target e hD,
      inter_comm e.target]
    exact hMap.symm
  apply (MeasurableEmbedding.subtype_coe D.isOpen.measurableSet).map_injective
  change Measure.map (Subtype.val : D → M) (Measure.map f.symm ν) =
    Measure.map (Subtype.val : D → M) ((developingSubdomainMeasure μ D).restrict f.source)
  rw [show f.source = Subtype.val ⁻¹' e.source from e.subtypeRestr_source hD,
    map_developingSubdomainMeasure_restrict μ D e.open_source.measurableSet,
    measurable_subtype_coe.aemeasurable.map_map_of_aemeasurable hm, ← hAreaD]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem f.open_target.measurableSet] with q hq
  exact developingBranch_subtypeRestr_inv e hD hq

/-- Select finitely many actual inverse-sheet charts from any such
neighborhoods of the compact closure, then restrict them to the open
subdomain. Every chart and every overlap belongs to one shared atlas. -/
theorem exists_finiteDevelopingScalarAtlas_of_local_area
    (μ : Measure M) (κ : M → E) (hκ : Measurable κ)
    (D : Opens M) (hD : Nonempty D) (hCompact : IsCompact (closure (D : Set M))) (U : Set M)
    (hLocal : ∀ x ∈ closure (D : Set M), ∃ e : OpenPartialHomeomorph M E,
      x ∈ e.source ∧ e.source ⊆ U ∧ EqOn e κ e.source ∧
      Measure.map e.symm ((volume : Measure E).restrict e.target) = μ.restrict e.source) :
    ∃ s : Finset (closure (D : Set M)), ∃ e : s → OpenPartialHomeomorph M E,
      (∀ i, (e i).source ⊆ U ∧ EqOn (e i) κ (e i).source) ∧
      ∃ A : DevelopingScalarAtlas (developingSubdomainMeasure μ D)
        (fun i => developingBranchDomain ((e i).subtypeRestr hD)),
        A.plane = κ ∘ Subtype.val ∧
        (∀ i, A.patch i = Subtype.val ⁻¹' (e i).source) ∧
        (∀ i q, q ∈ ((e i).subtypeRestr hD).target → (A.read i q : M) = (e i).symm q) ∧
        ∀ i j, (A.overlap i j : Set E) = κ '' (Subtype.val '' (A.patch i ∩ A.patch j)) := by
  classical
  have hEach (x : closure (D : Set M)) := hLocal x x.property
  choose e hx hUe hκe hArea using hEach
  have hcover : closure (D : Set M) ⊆ ⋃ x, (e x).source := by
    intro x hxc
    exact mem_iUnion_of_mem ⟨x, hxc⟩ (hx ⟨x, hxc⟩)
  obtain ⟨s, hs⟩ := hCompact.elim_finite_subcover (fun x => (e x).source) (fun x => (e x).open_source) hcover
  let e' (i : s) := (e i.val).subtypeRestr hD
  have hκe' (i : s) : EqOn (e' i) (κ ∘ Subtype.val) (e' i).source := fun x hx =>
    hκe i.val (by
      change x ∈ ((e i.val).subtypeRestr hD).source at hx
      rw [OpenPartialHomeomorph.subtypeRestr_source] at hx
      exact hx)
  have hCover' : (univ : Set D) ⊆ ⋃ i, (e' i).source := by
    intro x _
    obtain ⟨q, hq⟩ := mem_iUnion.1 (hs (subset_closure x.property))
    obtain ⟨hqₛ, hqx⟩ := mem_iUnion.1 hq
    refine mem_iUnion_of_mem ⟨q, hqₛ⟩ ?_
    change x ∈ ((e q).subtypeRestr hD).source
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hqx
  let _ : Nonempty D := hD
  let A := developingScalarAtlas_of_branches (κ ∘ Subtype.val) (hκ.comp measurable_subtype_coe)
    e' hκe' hCover' (fun i => map_developingBranch_subtypeRestr μ (e i.val) hD (hArea i.val))
  refine ⟨s, fun i => e i.val, fun i => ⟨hUe i.val, hκe i.val⟩, A, rfl, ?_, ?_, ?_⟩
  · exact fun i => (e i.val).subtypeRestr_source hD
  · intro i q hq
    change ((developingBranchRead (e' i) q : D) : M) = (e i.val).symm q
    rw [developingBranchRead_eq _ hq]
    exact developingBranch_subtypeRestr_inv (e i.val) hD hq
  · intro i j
    change (developingBranchOverlap (e' i) (e' j) : Set E) =
      κ '' (Subtype.val '' ((e' i).source ∩ (e' j).source))
    rw [developingBranchOverlap_eq_image (κ ∘ Subtype.val) (e' i) (e' j) (hκe' i), image_comp]

#print axioms map_developingBranch_subtypeRestr
#print axioms exists_finiteDevelopingScalarAtlas_of_local_area
end PLaplaceGenus.Wolff
