import WolffDevelopingAtlasOfBranches

noncomputable section

open Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Restrict the exact area law of a whole inverse sheet to any open
subwindow of its target. The physical patch uses this same inverse. -/
theorem map_inverseSheet_area_restrict
    (μ : Measure M) (e : OpenPartialHomeomorph M E)
    (hArea : Measure.map e.symm ((volume : Measure E).restrict e.target) = μ.restrict e.source)
    {O : Opens E} (hO : (O : Set E) ⊆ e.target) :
    Measure.map e.symm ((volume : Measure E).restrict O) = μ.restrict (e.symm '' (O : Set E)) := by
  let S := e.symm '' (O : Set E)
  have hS : IsOpen S := e.isOpen_image_symm_of_subset_target O.isOpen hO
  have hSs : S ⊆ e.source := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_target (hO hx)
  have hPre : e.symm ⁻¹' S ∩ e.target = (O : Set E) := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,he⟩,hx⟩
      exact (e.symm.injOn (hO hy) hx he) ▸ hy
    · intro hx
      exact ⟨mem_image_of_mem _ hx,hO hx⟩
  have hMeas : AEMeasurable e.symm ((volume : Measure E).restrict e.target) :=
    e.continuousOn_invFun.aemeasurable e.open_target.measurableSet
  have hMap := Measure.restrict_map_of_aemeasurable hMeas hS.measurableSet
  rw [hArea,Measure.restrict_restrict hS.measurableSet,inter_eq_left.mpr hSs,
    Measure.restrict_restrict₀ (hMeas.nullMeasurableSet_preimage hS.measurableSet),hPre] at hMap
  exact hMap.symm

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.map_inverseSheet_area_restrict
