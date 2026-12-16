import WolffLpRestriction
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PLaplaceGenus.Wolff

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {C : ℝ}

private def lpDominatedRead (h : ν ≤ ENNReal.ofReal C • μ)
    (u : Lp ℝ 2 μ) : Lp ℝ 2 ν :=
  (MemLp.of_measure_le_smul ENNReal.ofReal_ne_top h (Lp.memLp u)).toLp u

private theorem lpDominatedRead_ae (h : ν ≤ ENNReal.ofReal C • μ) (u : Lp ℝ 2 μ) :
    (lpDominatedRead h u : X → ℝ) =ᵐ[ν] u :=
  (MemLp.of_measure_le_smul ENNReal.ofReal_ne_top h (Lp.memLp u)).coeFn_toLp

private theorem lpDominatedRead_bound (hC : 0 ≤ C) (h : ν ≤ ENNReal.ofReal C • μ)
    (u : Lp ℝ 2 μ) : ‖lpDominatedRead h u‖ ≤ Real.sqrt C * ‖u‖ := by
  let a : ℝ≥0∞ := (ENNReal.ofReal C) ^ (1 / (2 : ℝ))
  have ha : a ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
  have ha' : a.toReal = Real.sqrt C := by
    rw [show a = ENNReal.ofReal C ^ (1 / (2 : ℝ)) from rfl,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hC, Real.sqrt_eq_rpow]
  have hu := (Lp.memLp u).eLpNorm_lt_top.ne
  have hb := eLpNorm_le_of_measure_le_smul h (f := (u : X → ℝ)) (p := 2)
  have hbound : eLpNorm (u : X → ℝ) 2 ν ≤ a * eLpNorm (u : X → ℝ) 2 μ := by
    simpa only [a, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul] using hb
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (lpDominatedRead_ae h u), ← ha',
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ha hu) hbound

/-- The identity on representatives, from the original L² measure to
a measure dominated by a finite scalar multiple of it. -/
def lpMeasureDominationL (hC : 0 ≤ C) (h : ν ≤ ENNReal.ofReal C • μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν := by
  let R := lpDominatedRead h
  have hR (u : Lp ℝ 2 μ) : (R u : X → ℝ) =ᵐ[ν] u := lpDominatedRead_ae h u
  have hac := Measure.absolutelyContinuous_of_le_smul h
  let T : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 ν :=
    { toFun := R
      map_add' := by
        intro u v
        apply Lp.ext
        refine (hR (u + v)).trans ?_
        have huv := hac.ae_le (Lp.coeFn_add u v)
        filter_upwards [huv, hR u, hR v, Lp.coeFn_add (R u) (R v)] with x ha hu hv hb
        simpa only [Pi.add_apply, hb, hu, hv] using ha
      map_smul' := by
        intro c u
        apply Lp.ext
        refine (hR (c • u)).trans ?_
        have hcu := hac.ae_le (Lp.coeFn_smul c u)
        filter_upwards [hcu, hR u, Lp.coeFn_smul c (R u)] with x ha hu hb
        change (c • u) x = (c • R u) x
        simpa only [Pi.smul_apply, hb, hu] using ha }
  exact T.mkContinuous (Real.sqrt C) (lpDominatedRead_bound hC h)

theorem lpMeasureDominationL_apply_ae (hC : 0 ≤ C) (h : ν ≤ ENNReal.ofReal C • μ)
    (u : Lp ℝ 2 μ) : (lpMeasureDominationL hC h u : X → ℝ) =ᵐ[ν] u :=
  lpDominatedRead_ae h u

theorem lpMeasureDominationL_norm_apply_le (hC : 0 ≤ C)
    (h : ν ≤ ENNReal.ofReal C • μ) (u : Lp ℝ 2 μ) :
    ‖lpMeasureDominationL hC h u‖ ≤ Real.sqrt C * ‖u‖ :=
  lpDominatedRead_bound hC h u

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.lpMeasureDominationL
#print axioms PLaplaceGenus.Wolff.lpMeasureDominationL_norm_apply_le
