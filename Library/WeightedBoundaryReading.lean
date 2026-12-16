import WeightedBoundaryFace
import WeightedBoundaryCGO

/-!
# Lemma 9, boundary step: chart covectors from complex readings

The link between step 2 (`WeightedBoundaryCGO`, bounds for the derivative of a complex-chart
reading) and the chart covectors of step 1 (`WeightedBoundaryFace`): if near a point `q` of the
closed chart core a smooth `u` reads as `W ∘ Φ` (`Φ : E → ℂ` differentiable at `q` with derivative
`D`), then `‖surfaceChartCovector u (c k) q‖ ≤ ‖DW(Φ q)‖ ‖D‖`
(`surfaceChartCovector_norm_le_of_reading`). For the CGO reading
`W = L(e^{τF}(a + ρ))/s` this gives the weighted covector bound
`e^{-τ Re F} s ‖du‖ ≤ ‖D‖ ((|τ| ‖DF‖ + ‖Ds‖/s)(‖a‖ + ‖ρ‖) + ‖Da‖ + ‖Dρ‖)` at `Φ q`
(`cgo_weighted_covector_le`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

omit [Fintype ι] in
include hc in
/-- **Chart covectors from complex readings.** If `u ∘ (c k).coordinates.symm = W ∘ Φ` near `q`
within the closed chart core, `Φ` has derivative `D` at `q` and `W` is differentiable at `Φ q`,
then `‖surfaceChartCovector u (c k) q‖ ≤ ‖DW(Φ q)‖ ‖D‖`. -/
theorem surfaceChartCovector_norm_le_of_reading {u : M → ℝ}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (k : ι) {q : E} (hq : q ∈ (c k).coordinateClosure)
    {Φ : E → ℂ} {D : E →L[ℝ] ℂ} (hΦ : HasFDerivAt Φ D q) {W : ℂ → ℝ}
    (hW : DifferentiableAt ℝ W (Φ q))
    (hread : ∀ᶠ y in 𝓝[(c k).coordinateClosure] q, W (Φ y) = u ((c k).coordinates.symm y)) :
    ‖surfaceChartCovector u (c k) q‖ ≤ ‖fderiv ℝ W (Φ q)‖ * ‖D‖ := by
  set K := (c k).coordinateClosure
  rw [surfaceChartCovector_eq_fderivWithin hc hu k hq]
  have hK : UniqueDiffWithinAt ℝ K q := uniqueDiffOn_coordinateClosure hc k q hq
  have hcomp : HasFDerivWithinAt (W ∘ Φ) ((fderiv ℝ W (Φ q)).comp D) K q :=
    (hW.hasFDerivAt.comp q hΦ).hasFDerivWithinAt
  have heq : (u ∘ (c k).coordinates.symm) =ᶠ[𝓝[K] q] (W ∘ Φ) := by
    filter_upwards [hread] with y hy
    exact hy.symm
  have hcomp' : HasFDerivWithinAt (u ∘ (c k).coordinates.symm) ((fderiv ℝ W (Φ q)).comp D) K q :=
    hcomp.congr_of_eventuallyEq heq (hread.self_of_nhdsWithin hq).symm
  rw [hcomp'.fderivWithin hK]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  calc ‖((fderiv ℝ W (Φ q)).comp D) (EuclideanSpace.single l 1)‖
      ≤ ‖(fderiv ℝ W (Φ q)).comp D‖ * ‖(EuclideanSpace.single l (1 : ℝ) : E)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ W (Φ q)‖ * ‖D‖ * 1 := by
        gcongr
        · exact ContinuousLinearMap.opNorm_comp_le _ _
        · simp
    _ = ‖fderiv ℝ W (Φ q)‖ * ‖D‖ := mul_one _

omit [Fintype ι] in
include hc in
/-- **The weighted CGO bound for chart covectors.** If near `q` (within the closed chart core) the
smooth `u` reads as `L(e^{τF}(a + ρ))/s ∘ Φ`, then at `z = Φ q`
`e^{-τ Re F(z)} s(z) ‖du‖ ≤ ‖D‖ ((|τ| ‖DF‖ + ‖Ds‖/s)(‖a‖ + ‖ρ‖) + ‖Da‖ + ‖Dρ‖)`. -/
theorem cgo_weighted_covector_le {u : M → ℝ} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (k : ι)
    {q : E} (hq : q ∈ (c k).coordinateClosure) {Φ : E → ℂ} {D : E →L[ℝ] ℂ}
    (hΦ : HasFDerivAt Φ D q) {F a ρ : ℂ → ℂ} {s : ℂ → ℝ} (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    {τ : ℝ} (hF : DifferentiableAt ℝ F (Φ q)) (ha : DifferentiableAt ℝ a (Φ q))
    (hρ : DifferentiableAt ℝ ρ (Φ q)) (hs : DifferentiableAt ℝ s (Φ q)) (hs0 : 0 < s (Φ q))
    (hread : ∀ᶠ y in 𝓝[(c k).coordinateClosure] q,
      L (Complex.exp ((τ : ℂ) * F (Φ y)) * (a (Φ y) + ρ (Φ y))) / s (Φ y) =
        u ((c k).coordinates.symm y)) :
    Real.exp (-(τ * (F (Φ q)).re)) * (s (Φ q) * ‖surfaceChartCovector u (c k) q‖) ≤
      ‖D‖ * ((|τ| * ‖fderiv ℝ F (Φ q)‖ + ‖fderiv ℝ s (Φ q)‖ / s (Φ q)) *
          (‖a (Φ q)‖ + ‖ρ (Φ q)‖) + (‖fderiv ℝ a (Φ q)‖ + ‖fderiv ℝ ρ (Φ q)‖)) := by
  set W : ℂ → ℝ := fun w => L (Complex.exp ((τ : ℂ) * F w) * (a w + ρ w)) / s w
  have hW : DifferentiableAt ℝ W (Φ q) := by
    have h1 : DifferentiableAt ℝ (fun w => Complex.exp ((τ : ℂ) * F w) * (a w + ρ w)) (Φ q) :=
      ((hF.const_mul (τ : ℂ)).cexp).mul (ha.add hρ)
    have h2 := (L.differentiableAt.comp (Φ q) h1).mul (hs.inv hs0.ne')
    convert h2 using 1
    funext w; simp [W, div_eq_mul_inv]
  have hcov := surfaceChartCovector_norm_le_of_reading hc hu k hq hΦ hW hread
  have hstep := cgo_weighted_deriv_le (τ := τ) L hL hF ha hρ hs hs0
  have hE : 0 ≤ Real.exp (-(τ * (F (Φ q)).re)) * s (Φ q) := by positivity
  calc Real.exp (-(τ * (F (Φ q)).re)) * (s (Φ q) * ‖surfaceChartCovector u (c k) q‖)
      = (Real.exp (-(τ * (F (Φ q)).re)) * s (Φ q)) * ‖surfaceChartCovector u (c k) q‖ := by ring
    _ ≤ (Real.exp (-(τ * (F (Φ q)).re)) * s (Φ q)) * (‖fderiv ℝ W (Φ q)‖ * ‖D‖) :=
        mul_le_mul_of_nonneg_left hcov hE
    _ = ‖D‖ * (Real.exp (-(τ * (F (Φ q)).re)) * (s (Φ q) * ‖fderiv ℝ W (Φ q)‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hstep (norm_nonneg _)

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceChartCovector_norm_le_of_reading
#print axioms PLaplaceGenus.cgo_weighted_covector_le
