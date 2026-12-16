import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PLaplaceGenus.Wolff

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

/-- The monotone-measure restriction of the scalar L² equivalence class. -/
def lpMeasureRestrictionL (h : ν ≤ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν := by
  let R (u : Lp ℝ 2 μ) := ((Lp.memLp u).mono_measure h).toLp u
  have hR (u : Lp ℝ 2 μ) : (R u : X → ℝ) =ᵐ[ν] u :=
    ((Lp.memLp u).mono_measure h).coeFn_toLp
  let T : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 ν :=
    { toFun := R
      map_add' := by
        intro u v
        apply Lp.ext
        refine (hR (u + v)).trans ?_
        have huv : ((u + v : Lp ℝ 2 μ) : X → ℝ) =ᵐ[ν] (u : X → ℝ) + (v : X → ℝ) :=
          (Lp.coeFn_add u v).filter_mono (ae_mono h)
        filter_upwards [huv, hR u, hR v, Lp.coeFn_add (R u) (R v)] with x ha hu hv hb
        simpa only [Pi.add_apply, hb, hu, hv] using ha
      map_smul' := by
        intro c u
        apply Lp.ext
        refine (hR (c • u)).trans ?_
        have hcu : ((c • u : Lp ℝ 2 μ) : X → ℝ) =ᵐ[ν] c • (u : X → ℝ) :=
          (Lp.coeFn_smul c u).filter_mono (ae_mono h)
        filter_upwards [hcu, hR u, Lp.coeFn_smul c (R u)] with x ha hu hb
        change (c • u) x = (c • R u) x
        simpa only [Pi.smul_apply, hb, hu] using ha }
  exact T.mkContinuous 1 fun u => by
    change ‖R u‖ ≤ 1 * ‖u‖
    rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hR u)]
    exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ h)

theorem lpMeasureRestrictionL_apply_ae (h : ν ≤ μ) (u : Lp ℝ 2 μ) :
    (lpMeasureRestrictionL h u : X → ℝ) =ᵐ[ν] u :=
  ((Lp.memLp u).mono_measure h).coeFn_toLp

theorem lpMeasureRestrictionL_norm_apply_le (h : ν ≤ μ) (u : Lp ℝ 2 μ) :
    ‖lpMeasureRestrictionL h u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (lpMeasureRestrictionL_apply_ae h u)]
  exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ h)

/-- Restricting through an intermediate measure gives the direct read
of the original physical equivalence class. -/
theorem lpMeasureRestrictionL_apply_comp {τ : Measure X} (h : ν ≤ μ) (h' : τ ≤ ν)
    (u : Lp ℝ 2 μ) :
    lpMeasureRestrictionL h' (lpMeasureRestrictionL h u) = lpMeasureRestrictionL (h'.trans h) u := by
  apply Lp.ext
  exact (lpMeasureRestrictionL_apply_ae h' (lpMeasureRestrictionL h u)).trans
    (((lpMeasureRestrictionL_apply_ae h u).filter_mono (ae_mono h')).trans
      (lpMeasureRestrictionL_apply_ae (h'.trans h) u).symm)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.lpMeasureRestrictionL

#print axioms PLaplaceGenus.Wolff.lpMeasureRestrictionL_apply_comp
