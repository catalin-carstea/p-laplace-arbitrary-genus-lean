import SurfaceDevelopingTestSpace
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace

namespace PLaplaceGenus

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  {O : Set M}

local notation "V" => (SurfaceCompactSmoothTests O)

theorem surfaceCompactSmoothTests_memLp (μ : Measure M) [IsFiniteMeasureOnCompacts μ] (f : V) :
    MemLp (f.val : M → ℝ) 2 μ :=
  f.property.1.continuous.memLp_of_hasCompactSupport f.property.2.1

/-- The exact L² representation of compact smooth tests. -/
def surfaceCompactSmoothTestsToLp (μ : Measure M) [IsFiniteMeasureOnCompacts μ] :
    V →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (surfaceCompactSmoothTests_memLp μ f).toLp f.val
  map_add' f g := MemLp.toLp_add (surfaceCompactSmoothTests_memLp μ f) (surfaceCompactSmoothTests_memLp μ g)
  map_smul' a f := MemLp.toLp_const_smul a (surfaceCompactSmoothTests_memLp μ f)

theorem surfaceCompactSmoothTestsToLp_ae (μ : Measure M) [IsFiniteMeasureOnCompacts μ] (f : V) :
    (surfaceCompactSmoothTestsToLp μ f : M → ℝ) =ᵐ[μ] f.val :=
  (surfaceCompactSmoothTests_memLp μ f).coeFn_toLp

/-- Test functions are determined pointwise by their L² classes when the
measure is positive on open sets meeting the testing region. -/
theorem surfaceCompactSmoothTestsToLp_injective (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hpos : ∀ W : Set M, IsOpen W → (W ∩ O).Nonempty → 0 < μ W) :
    Injective (surfaceCompactSmoothTestsToLp (O := O) μ) := by
  intro f g hfg
  have hae : f.val =ᵐ[μ] g.val := (surfaceCompactSmoothTestsToLp_ae μ f).symm.trans
    (hfg ▸ surfaceCompactSmoothTestsToLp_ae μ g)
  apply Subtype.ext
  funext x
  by_contra h
  let W := {y | f.val y ≠ g.val y}
  have hOW : x ∈ O := by
    by_cases hf : f.val x = 0
    · have hg : x ∈ support g.val := fun hg => h (hf.trans hg.symm)
      exact g.property.2.2 (subset_tsupport _ hg)
    · exact f.property.2.2 (subset_tsupport _ hf)
  have hW : IsOpen W := (isClosed_eq f.property.1.continuous g.property.1.continuous).isOpen_compl
  exact (hpos W hW ⟨x, h, hOW⟩).ne' (ae_iff.1 hae)

abbrev surfaceCompactSmoothTestsNorm (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (h : Injective (surfaceCompactSmoothTestsToLp (O := O) μ)) : NormedAddCommGroup V :=
  NormedAddCommGroup.induced V (Lp ℝ 2 μ) (surfaceCompactSmoothTestsToLp μ) h

/-- The ordinary real L² pairing, pulled back to the invariant smooth test
space with its positive-definite norm. -/
abbrev surfaceCompactSmoothTestsInnerProduct (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (h : Injective (surfaceCompactSmoothTestsToLp (O := O) μ)) :
    letI := surfaceCompactSmoothTestsNorm μ h
    InnerProductSpace ℝ V :=
  InnerProductSpace.induced (surfaceCompactSmoothTestsToLp μ)

theorem surfaceCompactSmoothTests_inner_eq_integral (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (h : Injective (surfaceCompactSmoothTestsToLp (O := O) μ)) (f g : V) :
    letI := surfaceCompactSmoothTestsNorm μ h
    letI := surfaceCompactSmoothTestsInnerProduct μ h
    ⟪f, g⟫_ℝ = ∫ x, f.val x * g.val x ∂μ := by
  change ⟪surfaceCompactSmoothTestsToLp μ f, surfaceCompactSmoothTestsToLp μ g⟫_ℝ = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [surfaceCompactSmoothTestsToLp_ae μ f, surfaceCompactSmoothTestsToLp_ae μ g] with x hf hg
  rw [hf, hg]
  simp [mul_comm]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceCompactSmoothTestsToLp_injective
#print axioms PLaplaceGenus.surfaceCompactSmoothTests_inner_eq_integral
