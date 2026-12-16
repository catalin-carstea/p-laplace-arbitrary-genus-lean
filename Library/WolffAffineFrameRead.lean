import WolffAffineRemainderCover
import WolffChartLinearOps

noncomputable section
open MeasureTheory Filter Function Set TopologicalSpace TauCeti
open scoped ENNReal BigOperators InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The gradient at the first-order level of any affine graph read has
exactly one factor of the dilation scale. -/
theorem AffineWkpRead.firstOrder_gradient_ae
    {U V : Opens E} {T : E → E} {h : ℝ} {k : ℕ}
    {u : AffineSobolevSpace V (k + 1)} {v : AffineSobolevSpace U (k + 1)}
    (hRead : AffineWkpRead T h (k + 1) u v) :
    (W1p.gradient (Wkp.firstOrder k v) : E → E) =ᵐ[(volume : Measure E).restrict U]
      fun x => h • W1p.gradient (Wkp.firstOrder k u) (T x) := by
  induction k with
  | zero =>
    simpa only [Wkp.firstOrder_zero, Wkp.iteratedGradient_zero, Nat.zero_add, pow_one] using hRead.1
  | succ k ih =>
    rw [Wkp.firstOrder_succ, Wkp.firstOrder_succ]
    exact ih hRead.2

/-- Restricting a graph section preserves the first derivative readout. -/
theorem chartDirectionalRead_restrictL_ae
    {U V : Opens E} (hUV : U ≤ V) (k : ℕ) (e : E)
    (u : AffineSobolevSpace V (k + 1)) :
    chartDirectionalRead k e (Wkp.restrictL hUV (k + 1) u) =ᵐ[(volume : Measure E).restrict U]
      chartDirectionalRead k e u := by
  induction k with
  | zero =>
    have h := Wkp.iteratedGradient_restrictL_ae hUV 0 u
    rw [Wkp.iteratedGradient_zero, Wkp.iteratedGradient_zero] at h
    filter_upwards [h] with x hx
    simp only [chartDirectionalRead, Wkp.firstOrder_zero, hx]
  | succ k ih =>
    have h := ih (Wkp.lowerOrder (k + 1) u)
    unfold chartDirectionalRead at *
    simp only [Wkp.firstOrder_succ]
    rw [Wkp.lowerOrder_restrictL hUV (k + 1) u]
    exact h

/-- A canonical coordinate derivative on the rescaled patch is the
pullback of the physical coordinate derivative multiplied by h. -/
theorem AffineWkpRead.chartDirectionalRead_ae
    {U V : Opens E} {T : E → E} {h : ℝ} {k : ℕ}
    {u : AffineSobolevSpace V (k + 1)} {v : AffineSobolevSpace U (k + 1)}
    (hRead : AffineWkpRead T h (k + 1) u v) (e : E) :
    chartDirectionalRead k e v =ᵐ[(volume : Measure E).restrict U]
      fun x => h * chartDirectionalRead k e u (T x) := by
  filter_upwards [hRead.firstOrder_gradient_ae] with x hx
  simp only [chartDirectionalRead, hx, real_inner_smul_right]

#print axioms AffineWkpRead.chartDirectionalRead_ae
#print axioms chartDirectionalRead_restrictL_ae
end PLaplaceGenus.Wolff
