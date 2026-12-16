import SurfaceOscillationT
import ExponentialSolutionsCoreFixedPoint

/-!
# Lemma "Existence and differentiated leading term", part 1: the fixed point

On the slice space `F.SliceSpace X` (continuous families on the core slices with the sup norm),
with `S = RS.Sop` the right inverse of `∂̄`, `T = RT.Sop` the right inverse of `∂`, the phase
multiplication `E_k = F.mulPhase hX Φ k` and a coefficient `q` (the slice of the `(1,1)`-coefficient
family `Qc` of `Q = q dV_g / (2i)`):

* `ParametrixData.expKernel` : `K_k = S ∘ E_k⁻¹ ∘ T ∘ E_k ∘ (q ·)`;
* `ParametrixData.tendsto_opNorm_expKernel` : `‖K_k‖ → 0` as `k → ∞` in `cobounded ℂ`;
* `ParametrixData.exists_expKernel_fixedPoint` : for `|k|` large there is `r_k` with
  `r_k = K_k (a + r_k)`, `‖r_k‖ ≤ 2 ‖K_k‖ ‖a‖`, and `‖r_k‖ → 0` (uniformly in the direction of
  `k`, since the filter is `cobounded ℂ`).
-/

open Set Filter Function Complex Metric Bornology
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

namespace ParametrixData

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} {F : HolChartFamily Y ι}
  [Fintype ι] [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {X : Set Y} {D D' : F.ParametrixData X}

/-- **The exponential kernel** `K_k = S ∘ E_k⁻¹ ∘ T ∘ E_k ∘ (q ·)` on the slice space. -/
def expKernel (hX : IsCompact X) (Φ : Y → ℂ) (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel) (q : F.SliceSpace X) (k : ℂ) :
    F.SliceSpace X →L[ℂ] F.SliceSpace X :=
  ((RS.Sop hX).comp (F.mulPhase hX Φ (-k))).comp
    ((RT.Sop hX).comp ((F.mulPhase hX Φ k).comp (ContinuousLinearMap.mul ℂ (F.SliceSpace X) q)))

theorem expKernel_apply (hX : IsCompact X) (Φ : Y → ℂ) (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel) (q : F.SliceSpace X) (k : ℂ) (u : F.SliceSpace X) :
    expKernel hX Φ RS RT q k u =
      RS.Sop hX (F.mulPhase hX Φ (-k) (RT.Sop hX (F.mulPhase hX Φ k (q * u)))) :=
  rfl

/-- **`‖K_k‖ → 0`** as `k → ∞` (uniformly in the direction of `k`). -/
theorem tendsto_opNorm_expKernel (hX : IsCompact X) {Φ : Y → ℂ} (hΦ : F.IsOscillatingPhase X Φ)
    (RS : D.FiniteRankCorrection) (RT : D'.FiniteRankCorrectionDel) (q : F.SliceSpace X) :
    Tendsto (fun k => ‖expKernel hX Φ RS RT q k‖) (cobounded ℂ) (𝓝 0) :=
  tendsto_opNorm_exponentialKernel_mul hX hΦ RS RT q

/-- **Lemma "Existence and differentiated leading term", part 1 (fixed point).** For `|k|`
large the equation `r = K_k (a + r)` has the solution `r k` with `‖r k‖ ≤ 2 ‖K_k‖ ‖a‖`, and
`‖r k‖ → 0` as `k → ∞` in `cobounded ℂ`. -/
theorem exists_expKernel_fixedPoint (hX : IsCompact X) {Φ : Y → ℂ}
    (hΦ : F.IsOscillatingPhase X Φ) (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel) (q a : F.SliceSpace X) :
    ∃ r : ℂ → F.SliceSpace X,
      (∀ᶠ k in cobounded ℂ, r k = expKernel hX Φ RS RT q k (a + r k) ∧
        ‖r k‖ ≤ 2 * (‖expKernel hX Φ RS RT q k‖ * ‖a‖)) ∧
      Tendsto (fun k => ‖r k‖) (cobounded ℂ) (𝓝 0) :=
  ExponentialSolutionsCore.exists_fixedPoint_family_tendsto_zero
    (tendsto_opNorm_expKernel hX hΦ RS RT q) a

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.tendsto_opNorm_expKernel
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_expKernel_fixedPoint
