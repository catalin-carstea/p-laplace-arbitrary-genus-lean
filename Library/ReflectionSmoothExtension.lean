import ReflectionHessianLp
import TauCeti.Analysis.Sobolev.Wkp.Restriction
open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal
namespace PLaplaceGenus

/-- The concrete 3,-2 reflection of smooth positive-half-plane data with square
integrable derivatives yields a full-plane W²,² extension and restricts back. -/
theorem exists_smooth_reflection_extension
    (u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hrep : Wkp.value 2 u =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) 0)] fun x => f x.ofLp)
    (h0 : Integrable (fun z => f z ^ 2) ((volume.restrict (Ioi 0)).prod volume))
    (h1 : Integrable (fun z => directionalDeriv (1,0) f z ^ 2) ((volume.restrict (Ioi 0)).prod volume))
    (h2 : Integrable (fun z => directionalDeriv (0,1) f z ^ 2) ((volume.restrict (Ioi 0)).prod volume))
    (h11 : Integrable (fun z => directionalDeriv (1,0) (directionalDeriv (1,0) f) z ^ 2) ((volume.restrict (Ioi 0)).prod volume))
    (h12 : Integrable (fun z => directionalDeriv (0,1) (directionalDeriv (1,0) f) z ^ 2) ((volume.restrict (Ioi 0)).prod volume))
    (h21 : Integrable (fun z => directionalDeriv (1,0) (directionalDeriv (0,1) f) z ^ 2) ((volume.restrict (Ioi 0)).prod volume))
    (h22 : Integrable (fun z => directionalDeriv (0,1) (directionalDeriv (0,1) f) z ^ 2) ((volume.restrict (Ioi 0)).prod volume)) :
    ∃ U : Wkp (volume : Measure ReflectionPlane) ⊤ 2 2,
      Wkp.value 2 U =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)] reflectedValue f ∧
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 U) =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)] reflectedGradient f ∧
      Wkp.iteratedGradient 1 U =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)] reflectedHessian f ∧
      Wkp.value 2 U =ᵐ[(volume : Measure ReflectionPlane).restrict (normalHalfSpace (E := ℝ) 0)] Wkp.value 2 u := by
  obtain ⟨U, hv, hg, hH⟩ := exists_reflection_canonical_graph f hf
    (reflectedValue_memLp f hf h0) (reflectedGradient_memLp f hf h1 h2)
    (reflectedHessian_memLp f hf h11 h12 h21 h22)
  refine ⟨U, hv, hg, hH, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.mpr (le_top : normalHalfSpace (E := ℝ) 0 ≤ ⊤)) hv,
    hrep, ae_restrict_mem (normalHalfSpace (E := ℝ) 0).isOpen.measurableSet] with x hx hu hx0
  have hpos : 0 < x.ofLp.1 := (mem_normalHalfSpace 0 x).1 hx0
  rw [hx, hu]
  exact Set.piecewise_eq_of_mem _ _ _ (le_of_lt hpos)

#print axioms exists_smooth_reflection_extension
end PLaplaceGenus
