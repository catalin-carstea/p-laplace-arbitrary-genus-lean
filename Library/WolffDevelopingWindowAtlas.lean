import WolffDevelopingAtlasSubdomain

noncomputable section

set_option maxHeartbeats 1800000

open Function Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι : Type*} [TopologicalSpace M]

/-- Keep an inverse sheet on a prescribed open window of its target. -/
def developingWindowBranch (e : OpenPartialHomeomorph M E) (V : Opens E) :
    OpenPartialHomeomorph M E :=
  (e.symm.restrOpen (V : Set E) V.isOpen).symm

theorem developingWindowBranch_target (e : OpenPartialHomeomorph M E) (V : Opens E)
    (hV : (V : Set E) ⊆ e.target) :
    (developingWindowBranch e V).target = V :=
  inter_eq_right.mpr hV

theorem developingWindowBranch_source (e : OpenPartialHomeomorph M E) (V : Opens E)
    (hV : (V : Set E) ⊆ e.target) :
    (developingWindowBranch e V).source = e.symm '' (V : Set E) := by
  change (developingWindowBranch e V).symm.target = _
  rw [← (developingWindowBranch e V).symm.image_source_eq_target]
  change e.symm '' (developingWindowBranch e V).target = _
  rw [developingWindowBranch_target e V hV]

variable [MeasurableSpace M] [BorelSpace M]

theorem map_developingWindowBranch {μ : Measure M}
    (e : OpenPartialHomeomorph M E) (V : Opens E) (hV : (V : Set E) ⊆ e.target)
    (hArea : Measure.map e.symm ((volume : Measure E).restrict e.target) = μ.restrict e.source) :
    Measure.map (developingWindowBranch e V).symm
      ((volume : Measure E).restrict (developingWindowBranch e V).target) =
      μ.restrict (developingWindowBranch e V).source := by
  let S := (developingWindowBranch e V).source
  let m := (volume : Measure E).restrict e.target
  have hS : IsOpen S := (developingWindowBranch e V).open_source
  have hSE : S ⊆ e.source := by
    change (developingWindowBranch e V).source ⊆ e.source
    rw [developingWindowBranch_source e V hV]
    exact (image_mono hV).trans e.symm.mapsTo.image_subset
  have hae : AEMeasurable e.symm m :=
    e.continuousOn_invFun.aemeasurable e.open_target.measurableSet
  have hpre : e.symm ⁻¹' S =ᵐ[m] (V : Set E) := by
    refine (ae_restrict_mem e.open_target.measurableSet).mono fun x hx => ?_
    change e.symm x ∈ (developingWindowBranch e V).source ↔ _
    rw [developingWindowBranch_source e V hV]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rwa [← e.symm.injOn (hV hy) hx hyx]
    · exact fun hxV => mem_image_of_mem e.symm hxV
  have hMap := Measure.restrict_map_of_aemeasurable hae hS.measurableSet
  rw [hArea, Measure.restrict_restrict hS.measurableSet, inter_eq_left.mpr hSE] at hMap
  rw [Measure.restrict_congr_set hpre, Measure.restrict_restrict V.isOpen.measurableSet,
    inter_eq_left.mpr hV] at hMap
  rw [developingWindowBranch_target e V hV]
  exact hMap.symm

omit [TopologicalSpace M] [BorelSpace M] in
private theorem developingScalarAtlas_read_cast {μ : Measure M} {U V : ι → Opens E}
    (h : U = V) (A : DevelopingScalarAtlas μ U) :
    (show DevelopingScalarAtlas μ V from h ▸ A).read = A.read := by
  cases h
  rfl

omit [TopologicalSpace M] [BorelSpace M] in
private theorem developingScalarAtlas_patch_cast {μ : Measure M} {U V : ι → Opens E}
    (h : U = V) (A : DevelopingScalarAtlas μ U) :
    (show DevelopingScalarAtlas μ V from h ▸ A).patch = A.patch := by
  cases h
  rfl

omit [TopologicalSpace M] [BorelSpace M] in
private theorem developingScalarAtlas_overlap_cast {μ : Measure M} {U V : ι → Opens E}
    (h : U = V) (A : DevelopingScalarAtlas μ U) :
    (show DevelopingScalarAtlas μ V from h ▸ A).overlap = A.overlap := by
  cases h
  rfl

/-- On the physical union of the open windows, the actual inverse-sheet
atlas has exactly the prescribed planar windows, even when different
windows represent different sheets over the same planar points. -/
theorem exists_developingAtlas_on_window_union_exact
    (μ : Measure M) (κ : M → E) (hκ : Measurable κ)
    (e : ι → OpenPartialHomeomorph M E) (V : ι → Opens E)
    (hV : ∀ i, (V i : Set E) ⊆ (e i).target)
    (he : ∀ i, EqOn (e i) κ (e i).source)
    (hArea : ∀ i, Measure.map (e i).symm ((volume : Measure E).restrict (e i).target) =
      μ.restrict (e i).source)
    (D : Opens M) (hD : Nonempty D)
    (hUnion : (D : Set M) = ⋃ i, (e i).symm '' (V i : Set E)) :
    ∃ A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) V,
      (∀ i x, x ∈ V i → (A.read i x : M) = (e i).symm x) ∧
      (∀ i, A.patch i = Subtype.val ⁻¹' (developingWindowBranch (e i) (V i)).source) ∧
      ∀ i j, (A.overlap i j : Set E) = κ '' (Subtype.val '' (A.patch i ∩ A.patch j)) := by
  let e' (i : ι) := developingWindowBranch (e i) (V i)
  let b (i : ι) := (e' i).subtypeRestr hD
  have hD' (i : ι) : (e' i).source ⊆ D := by
    rw [hUnion, developingWindowBranch_source _ _ (hV i)]
    exact subset_iUnion (fun j => (e j).symm '' (V j : Set E)) i
  have heq (i : ι) : (b i).target = (V i : Set E) := by
    rw [developingBranch_subtypeRestr_target, developingWindowBranch_target _ _ (hV i)]
    exact inter_eq_left.mpr fun x hx => hD' i
      ((e' i).map_target ((developingWindowBranch_target _ _ (hV i)).symm ▸ hx))
  have he' (i : ι) : EqOn (b i) (κ ∘ Subtype.val) (b i).source := by
    intro x hx
    change e i x = κ x
    apply he i
    rw [show (b i).source = Subtype.val ⁻¹' (e' i).source from (e' i).subtypeRestr_source hD] at hx
    rw [show (e' i).source = (e i).symm '' (V i : Set E) from developingWindowBranch_source _ _ (hV i)] at hx
    exact ((image_mono (hV i)).trans (e i).symm.mapsTo.image_subset) hx
  have hcover : (univ : Set D) ⊆ ⋃ i, (b i).source := by
    intro x _
    have hx : (x : M) ∈ (D : Set M) := x.property
    rw [hUnion] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine mem_iUnion_of_mem i ?_
    rw [(e' i).subtypeRestr_source hD]
    exact (developingWindowBranch_source _ _ (hV i)).symm ▸ hi
  let _ : Nonempty D := hD
  let B := developingScalarAtlas_of_branches (κ ∘ Subtype.val) (hκ.comp measurable_subtype_coe)
    b he' hcover (fun i => map_developingBranch_subtypeRestr μ (e' i) hD
      (map_developingWindowBranch _ _ (hV i) (hArea i)))
  have hFamilies : (fun i => developingBranchDomain (b i)) = V :=
    funext fun i => Opens.ext (heq i)
  let A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) V := hFamilies ▸ B
  have hRead : A.read = B.read := developingScalarAtlas_read_cast hFamilies B
  have hPatch : A.patch = B.patch := developingScalarAtlas_patch_cast hFamilies B
  have hOverlap : A.overlap = B.overlap := developingScalarAtlas_overlap_cast hFamilies B
  refine ⟨A,?_,?_,?_⟩
  · intro i x hx
    rw [hRead]
    have hxb : x ∈ (b i).target := (heq i).symm ▸ hx
    change ((developingBranchRead (b i) x : D) : M) = (e i).symm x
    rw [developingBranchRead_eq _ hxb, developingBranch_subtypeRestr_inv _ hD hxb]
    rfl
  · intro i
    rw [hPatch]
    exact (e' i).subtypeRestr_source hD
  · intro i j
    rw [hOverlap,hPatch]
    change (developingBranchOverlap (b i) (b j) : Set E) =
      κ '' (Subtype.val '' ((b i).source ∩ (b j).source))
    rw [image_image]
    exact developingBranchOverlap_eq_image (κ ∘ Subtype.val) (b i) (b j) (he' i)

/-- The literal atlas of a union of windows has the stated inverse read. -/
theorem exists_developingAtlas_on_window_union
    (μ : Measure M) (κ : M → E) (hκ : Measurable κ)
    (e : ι → OpenPartialHomeomorph M E) (V : ι → Opens E)
    (hV : ∀ i, (V i : Set E) ⊆ (e i).target)
    (he : ∀ i, EqOn (e i) κ (e i).source)
    (hArea : ∀ i, Measure.map (e i).symm ((volume : Measure E).restrict (e i).target) =
      μ.restrict (e i).source)
    (D : Opens M) (hD : Nonempty D)
    (hUnion : (D : Set M) = ⋃ i, (e i).symm '' (V i : Set E)) :
    ∃ A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) V,
      ∀ i x, x ∈ V i → (A.read i x : M) = (e i).symm x := by
  obtain ⟨A,hRead,_,_⟩ := exists_developingAtlas_on_window_union_exact μ κ hκ e V hV he hArea D hD hUnion
  exact ⟨A,hRead⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- Restricting a literal open window to a physical domain that contains
its whole image preserves its planar target. -/
theorem developingWindowBranch_subtypeRestr_domain
    (e : OpenPartialHomeomorph M E) (V : Opens E) (hV : (V : Set E) ⊆ e.target)
    {D : Opens M} (hD : Nonempty D) (hPhysical : e.symm '' (V : Set E) ⊆ D) :
    developingBranchDomain ((developingWindowBranch e V).subtypeRestr hD) = V := by
  apply Opens.ext
  change ((developingWindowBranch e V).subtypeRestr hD).target = (V : Set E)
  rw [developingBranch_subtypeRestr_target,developingWindowBranch_target _ _ hV]
  exact inter_eq_left.mpr fun q hq => hPhysical ⟨q,hq,rfl⟩

#print axioms PLaplaceGenus.Wolff.map_developingWindowBranch
#print axioms PLaplaceGenus.Wolff.exists_developingAtlas_on_window_union_exact
#print axioms PLaplaceGenus.Wolff.exists_developingAtlas_on_window_union
