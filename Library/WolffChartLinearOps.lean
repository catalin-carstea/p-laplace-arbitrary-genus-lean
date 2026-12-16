module

public import PlanarH3Multiplication
public import WolffPlanarSobolev
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication

public section

noncomputable section
open MeasureTheory Filter Set TopologicalSpace TauCeti
open scoped ENNReal ContDiff BigOperators InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Opens E}
local notation "ν" => Measure.restrict (volume : Measure E) Ω

theorem chart_value_finset_sum_ae {ι : Type*} (k : ℕ) (s : Finset ι)
    (u : ι → ChartH Ω k) :
    (Wkp.value k (∑ i ∈ s, u i) : E → ℝ) =ᵐ[ν] fun x => ∑ i ∈ s, Wkp.value k (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ← Wkp.valueL_apply, map_zero]
    exact Lp.coeFn_zero _ _ _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Wkp.value_add k (u i) (∑ j ∈ s, u j)]
    filter_upwards [Lp.coeFn_add (Wkp.value k (u i)) (Wkp.value k (∑ j ∈ s, u j)), ih]
      with x hx hs
    simp only [hx, Pi.add_apply, hs]

theorem chart_value_linear_combination_ae {k : ℕ} (t : ℝ) (u v : ChartH Ω k) :
    (Wkp.value k (t • u + v) : E → ℝ) =ᵐ[ν]
      fun x => t * Wkp.value k u x + Wkp.value k v x := by
  rw [Wkp.value_add k, Wkp.value_smul k]
  filter_upwards [Lp.coeFn_add (t • Wkp.value k u) (Wkp.value k v),
    Lp.coeFn_smul t (Wkp.value k u)] with x ha hs
  simp only [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul]

/-- Pointwise weak directional derivative in the declared canonical Sobolev graph. -/
@[expose] def chartDirectionalRead (k : ℕ) (v : E) (u : ChartH Ω (k + 1)) (x : E) : ℝ :=
  ⟪v, W1p.gradient (Wkp.firstOrder k u) x⟫_ℝ

theorem chartDirectionalL_value_ae (k : ℕ) (v : E) (u : ChartH Ω (k + 1)) :
    (Wkp.value k (sobolevDirectionalL k v u) : E → ℝ) =ᵐ[ν] chartDirectionalRead k v u := by
  have h := (W1p.hasWeakFDerivOn (Wkp.firstOrder k u)).hasWeakLineDerivOn v
  rw [Wkp.value_firstOrder] at h
  filter_upwards [(sobolevDirectionalL_weak k v u).ae_eq h] with x hx
  unfold chartDirectionalRead
  rw [hx, innerSL_apply_apply, real_inner_comm]

/-- A norm-bounded multiplier witness identifies the canonical continuous
smooth multiplier on the same weak graph. -/
theorem exists_chart_smooth_multiplierL (k : ℕ) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hΩ : IsCompact (closure (Ω : Set E))) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : ChartH Ω k, ∃ v : ChartH Ω k,
      (Wkp.value k v : E → ℝ) =ᵐ[ν] (fun x => g x * Wkp.value k u x) ∧
        ‖v‖ ≤ C * ‖u‖) :
    ∃ M : ChartH Ω k →L[ℝ] ChartH Ω k,
      (∀ u, (Wkp.value k (M u) : E → ℝ) =ᵐ[ν] fun x => g x * Wkp.value k u x) ∧
      ‖M‖ ≤ C := by
  let M := Wkp.contDiffOnSMulL (mu := volume) (Omega := Ω) (p := 2)
    isOpen_univ hΩ (subset_univ _) k hg.contDiffOn
  refine ⟨M, (fun u => Wkp.value_contDiffOnSMulL_ae isOpen_univ hΩ
    (subset_univ _) k hg.contDiffOn u), ContinuousLinearMap.opNorm_le_bound _ hC ?_⟩
  intro u
  obtain ⟨v, hv, hn⟩ := h u
  have he : v = M u :=
    (Wkp.eq_contDiffOnSMulL_iff isOpen_univ hΩ (subset_univ _) k hg.contDiffOn).2 hv
  simpa only [he] using hn

#print axioms chartDirectionalL_value_ae
#print axioms exists_chart_smooth_multiplierL
end PLaplaceGenus.Wolff
