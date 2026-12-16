import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

open Filter Topology

namespace PLaplaceGenus
namespace ExponentialSolutionsCore

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- A solution `r = K (a + r)` of norm at most `2 ‖K a‖` is forced when `‖K‖ ≤ 1/2`. -/
theorem fixedPoint_unique {K : E →L[𝕜] E} (hK : ‖K‖ ≤ 1 / 2) {a r s : E}
    (hr : r = K (a + r)) (hs : s = K (a + s)) : r = s := by
  have h : r - s = K (r - s) := by
    calc r - s = K (a + r) - K (a + s) := by rw [← hr, ← hs]
      _ = K (r - s) := by rw [← map_sub]; congr 1; abel
  have h1 : ‖r - s‖ ≤ ‖K‖ * ‖r - s‖ := by
    calc ‖r - s‖ = ‖K (r - s)‖ := by rw [← h]
      _ ≤ _ := K.le_opNorm _
  have : ‖r - s‖ ≤ 1 / 2 * ‖r - s‖ :=
    h1.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  have h0 : ‖r - s‖ = 0 := by linarith [norm_nonneg (r - s)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

theorem norm_le_of_fixedPoint {K : E →L[𝕜] E} (hK : ‖K‖ ≤ 1 / 2) {a r : E}
    (hr : r = K (a + r)) : ‖r‖ ≤ 2 * ‖K a‖ := by
  have h : r = K a + K r := by
    rw [← map_add]; exact hr
  have h1 : ‖K r‖ ≤ 1 / 2 * ‖r‖ :=
    (K.le_opNorm r).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  have : ‖r‖ ≤ ‖K a‖ + ‖K r‖ := by
    calc ‖r‖ = ‖K a + K r‖ := by rw [← h]
      _ ≤ _ := norm_add_le _ _
  linarith

/-- **Fixed point with small operator.** Existence, uniqueness and the bound. -/
theorem exists_unique_fixedPoint [CompleteSpace E] {K : E →L[𝕜] E} (hK : ‖K‖ ≤ 1 / 2) (a : E) :
    ∃! r : E, r = K (a + r) ∧ ‖r‖ ≤ 2 * ‖K a‖ := by
  have hlip : LipschitzWith (1 / 2 : NNReal) (fun r : E => K (a + r)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    calc ‖K (a + x - (a + y))‖ ≤ ‖K‖ * ‖a + x - (a + y)‖ := K.le_opNorm _
      _ ≤ 1 / 2 * ‖a + x - (a + y)‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)
      _ = ((1 / 2 : NNReal) : ℝ) * ‖x - y‖ := by
        rw [show a + x - (a + y) = x - y by abel]; simp
  have hc : ContractingWith (1 / 2 : NNReal) (fun r : E => K (a + r)) :=
    ⟨by rw [← NNReal.coe_lt_coe]; norm_num, hlip⟩
  have hfix : ContractingWith.fixedPoint _ hc = K (a + ContractingWith.fixedPoint _ hc) :=
    (ContractingWith.fixedPoint_isFixedPt (hf := hc)).symm
  refine ⟨ContractingWith.fixedPoint _ hc, ⟨hfix, norm_le_of_fixedPoint hK hfix⟩, ?_⟩
  rintro s ⟨hs, -⟩
  exact fixedPoint_unique hK hs hfix

/-- **Family version.** If `‖K k‖ → 0` then eventually the fixed points exist and their norms
tend to zero. -/
theorem exists_fixedPoint_family_tendsto_zero [CompleteSpace E] {ι : Type*} {l : Filter ι}
    {K : ι → E →L[𝕜] E} (hK : Tendsto (fun k => ‖K k‖) l (𝓝 0)) (a : E) :
    ∃ r : ι → E, (∀ᶠ k in l, r k = K k (a + r k) ∧ ‖r k‖ ≤ 2 * (‖K k‖ * ‖a‖)) ∧
      Tendsto (fun k => ‖r k‖) l (𝓝 0) := by
  classical
  let r : ι → E := fun k =>
    if h : ‖K k‖ ≤ 1 / 2 then (exists_unique_fixedPoint h a).exists.choose else 0
  have hev : ∀ᶠ k in l, ‖K k‖ ≤ 1 / 2 :=
    hK.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1 / 2)) |>.mono fun _ => id
  have hmain : ∀ᶠ k in l, r k = K k (a + r k) ∧ ‖r k‖ ≤ 2 * (‖K k‖ * ‖a‖) := by
    filter_upwards [hev] with k hk
    have hspec := (exists_unique_fixedPoint hk a).exists.choose_spec
    have hrk : r k = (exists_unique_fixedPoint hk a).exists.choose := by simp only [r, hk, dite_true]
    rw [hrk]
    refine ⟨hspec.1, ?_⟩
    have h1 := norm_le_of_fixedPoint hk hspec.1
    have h2 : ‖K k a‖ ≤ ‖K k‖ * ‖a‖ := (K k).le_opNorm a
    linarith
  refine ⟨r, hmain, ?_⟩
  have hbound : Tendsto (fun k => 2 * (‖K k‖ * ‖a‖)) l (𝓝 0) := by
    simpa using (hK.mul_const ‖a‖).const_mul 2
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hmain.mono fun _ h => h.2) hbound

end ExponentialSolutionsCore
end PLaplaceGenus

#print axioms PLaplaceGenus.ExponentialSolutionsCore.exists_unique_fixedPoint
#print axioms PLaplaceGenus.ExponentialSolutionsCore.exists_fixedPoint_family_tendsto_zero
