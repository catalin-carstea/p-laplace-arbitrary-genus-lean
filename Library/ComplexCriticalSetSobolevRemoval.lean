import CriticalSetSobolevRemoval
import WeakChartBeltrami

open Filter Set MeasureTheory TopologicalSpace TauCeti Complex
open scoped ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)

/-- A continuous complex field that is C¹ off its zero set and has
finite classical Dirichlet energy there belongs to W¹². No geometric
hypothesis is imposed on the zero set. -/
theorem exists_complexChartW12_of_continuousOn_off_zero
    {Ω : Opens E} [IsFiniteMeasure ((volume : Measure E).restrict (Ω : Set E))] {f : E → ℂ}
    (hF : ContinuousOn f Ω) (hC : ∀ x ∈ Ω, f x ≠ 0 → ContDiffAt ℝ 1 f x)
    (hf : MemLp f 2 ((volume : Measure E).restrict (Ω : Set E)))
    (hD : MemLp (fderiv ℝ f) 2 ((volume : Measure E).restrict {x | x ∈ (Ω : Set E) ∧ f x ≠ 0})) :
    ∃ u v : ChartW12 Ω,
      weakChartComplexField u v =ᵐ[(volume : Measure E).restrict (Ω : Set E)] f := by
  let P := {x | x ∈ (Ω : Set E) ∧ f x ≠ 0}
  have comp (L : ℂ →L[ℝ] ℝ) :
      ∃ u : ChartW12 Ω,
        W1p.value u =ᵐ[(volume : Measure E).restrict (Ω : Set E)] L ∘ f := by
    let g : E → ℝ := L ∘ f
    let S := {x | x ∈ (Ω : Set E) ∧ g x ≠ 0}
    have hgc : ContinuousOn g Ω := L.continuous.comp_continuousOn hF
    have hS : IsOpen S := by
      have he : S = (Ω : Set E) ∩ g ⁻¹' ({0} : Set ℝ)ᶜ := by ext x; simp [S]
      rw [he]
      exact hgc.isOpen_inter_preimage Ω.isOpen isOpen_compl_singleton
    have hSΩ : S ⊆ Ω := fun _ hx => hx.1
    have hSn (x : E) (hx : g x ≠ 0) : f x ≠ 0 := by
      intro hz
      exact hx (by simp [g, hz])
    have hSP : S ⊆ P := fun x hx => ⟨hx.1, hSn x hx.2⟩
    have hDsep := hD.mono_measure (Measure.restrict_mono hSP le_rfl)
    have hmp := (ContinuousLinearMap.compL ℝ E ℂ ℝ L).comp_memLp' hDsep
    have hDer : (fun x => L.comp (fderiv ℝ f x)) =ᵐ[(volume : Measure E).restrict S] fderiv ℝ g := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) hS.measurableSet] with x hx
      exact (L.hasFDerivAt.comp x ((hC x hx.1 (hSn x hx.2)).differentiableAt one_ne_zero).hasFDerivAt).fderiv.symm
    have hDg : MemLp (fderiv ℝ g) 2 ((volume : Measure E).restrict S) := hmp.ae_eq hDer
    have hDgi : MemLp (S.indicator (fderiv ℝ g)) 2 ((volume : Measure E).restrict (Ω : Set E)) := by
      apply (memLp_indicator_iff_restrict (f := fderiv ℝ g) (μ := (volume : Measure E).restrict (Ω : Set E)) hS.measurableSet.nullMeasurableSet).2
      rwa [Measure.restrict_restrict_of_subset hSΩ]
    have hDa : S.indicator (fderiv ℝ g) =ᵐ[(volume : Measure E).restrict (Ω : Set E)]
        {x | g x ≠ 0}.indicator (fderiv ℝ g) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) Ω.isOpen.measurableSet] with x hx
      by_cases hnx : g x ≠ 0
      · rw [indicator_of_mem (show x ∈ S from ⟨hx, hnx⟩), indicator_of_mem hnx]
      · rw [indicator_of_notMem (fun hm : x ∈ S => hnx hm.2), indicator_of_notMem hnx]
    obtain ⟨u, hu, _⟩ := exists_surfaceChartW12_of_continuousOn_off_zero hgc
      (fun x hx hn => L.contDiff.contDiffAt.comp x (hC x hx (hSn x hn))) (L.comp_memLp' hf) (hDgi.ae_eq hDa)
    exact ⟨u, hu⟩
  obtain ⟨u, hu⟩ := comp Complex.reCLM
  obtain ⟨v, hv⟩ := comp Complex.imCLM
  refine ⟨u, v, ?_⟩
  filter_upwards [hu, hv] with x hx hy
  exact Complex.ext hx hy

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_complexChartW12_of_continuousOn_off_zero
