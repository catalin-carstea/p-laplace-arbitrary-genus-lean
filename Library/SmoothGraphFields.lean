import HalfSpaceProductLp
import TauCeti.Analysis.Sobolev.Wkp.Classical
open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Gradient
namespace PLaplaceGenus

/-- The value, classical gradient, and classical derivative of the gradient of a
smooth representative of a half-space W²,² class all lie in canonical L². -/
theorem smooth_halfSpace_fields_memLp
    (u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)
    (f : ReflectionPlane → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hrep : Wkp.value 2 u =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) 0)] f) :
    MemLp f 2 (volume.restrict (normalHalfSpace (E := ℝ) 0)) ∧
    MemLp (gradient f) 2 (volume.restrict (normalHalfSpace (E := ℝ) 0)) ∧
    MemLp (fderiv ℝ (gradient f)) 2 (volume.restrict (normalHalfSpace (E := ℝ) 0)) := by
  have hv := (Lp.memLp (Wkp.value 2 u)).ae_eq hrep
  have hg := Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (Wkp.lowerOrder 1 u)
    (hf.of_le (by simp)).contDiffOn (by simpa only [← Wkp.value_succ] using hrep)
  have hmG := (Lp.memLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))).ae_eq hg
  have hH := Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 u
    (hf.of_le (by simp)).contDiffOn hrep
  have hmH := (Lp.memLp (Wkp.iteratedGradient 1 u)).ae_eq hH
  refine ⟨hv, ?_, ?_⟩
  · simpa only [iteratedGradientChain_zero] using hmG
  · simpa only [iteratedGradientChain_succ, iteratedGradientChain_zero] using hmH

#print axioms smooth_halfSpace_fields_memLp
end PLaplaceGenus
