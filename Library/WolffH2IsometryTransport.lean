module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Wkp.LinearIsometry

@[expose] public section

noncomputable section

set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal

namespace PLaplaceGenus.Wolff

variable {E E' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {ν : Measure E'} [ν.IsAddHaarMeasure]
  {U : Opens E} {V : Opens E'} {e : E ≃ₗᵢ[ℝ] E'}

def wkpWeightTwo (h : ℝ) (u : Wkp μ U 2 2) : ℝ :=
  ‖Wkp.value 2 u‖ ^ 2 +
    (h * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖) ^ 2 +
    (h ^ 2 * ‖Wkp.iteratedGradient 1 u‖) ^ 2

private theorem norm_iteratedGradient_comp_linearIsometry (he : MeasurePreserving e μ ν)
    (hUV : (U : Set E) = e ⁻¹' V) (k : ℕ) (u : Wkp ν V 2 (k + 1)) :
    ‖Wkp.iteratedGradient k (Wkp.compLinearIsometryEquiv he hUV (k + 1) u)‖ =
      ‖Wkp.iteratedGradient k u‖ := by
  have hequ := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq
    k (Wkp.compLinearIsometryEquiv he hUV (k + 1) u)
  rw [Wkp.lowerOrder_compLinearIsometryEquiv, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map] at hequ
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith only [hequ, Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u])

private theorem norm_value_comp_linearIsometry (he : MeasurePreserving e μ ν)
    (hUV : (U : Set E) = e ⁻¹' V) (k : ℕ) (u : Wkp ν V 2 k) :
    ‖Wkp.value k (Wkp.compLinearIsometryEquiv he hUV k u)‖ = ‖Wkp.value k u‖ := by
  induction k with
  | zero => simp only [Wkp.value_zero, LinearIsometryEquiv.norm_map]
  | succ k ih =>
    rw [Wkp.value_succ, Wkp.value_succ, Wkp.lowerOrder_compLinearIsometryEquiv]
    exact ih _

/-- A measure-preserving linear isometry transports an order-two
Sobolev section and preserves all its semiclassical weights. -/
theorem exists_H2_isometric_pullback (he : MeasurePreserving e μ ν)
    (hUV : (U : Set E) = e ⁻¹' V) :
    ∃ T : Wkp ν V 2 2 →L[ℝ] Wkp μ U 2 2,
      (∀ u, (Wkp.value 2 (T u) : E → ℝ) =ᵐ[μ.restrict U] fun x => Wkp.value 2 u (e x)) ∧
      ∀ h u, wkpWeightTwo h (T u) = wkpWeightTwo h u := by
  let P := Wkp.compLinearIsometryEquiv (p := (2 : ℝ≥0∞)) he hUV 2
  refine ⟨P.toLinearIsometry.toContinuousLinearMap,
    Wkp.value_compLinearIsometryEquiv_ae he hUV 2, fun h u => ?_⟩
  change wkpWeightTwo h (P u) = wkpWeightTwo h u
  have hV : ‖Wkp.value 2 (P u)‖ = ‖Wkp.value 2 u‖ :=
    norm_value_comp_linearIsometry he hUV 2 u
  have hLower : Wkp.lowerOrder 1 (P u) =
      Wkp.compLinearIsometryEquiv he hUV 1 (Wkp.lowerOrder 1 u) :=
    Wkp.lowerOrder_compLinearIsometryEquiv he hUV 1 u
  have hG : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (P u))‖ =
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ :=
    (congrArg (fun z : Wkp μ U 2 1 => ‖Wkp.iteratedGradient 0 z‖) hLower).trans
      (norm_iteratedGradient_comp_linearIsometry he hUV 0 (Wkp.lowerOrder 1 u))
  have hH : ‖Wkp.iteratedGradient 1 (P u)‖ = ‖Wkp.iteratedGradient 1 u‖ :=
    norm_iteratedGradient_comp_linearIsometry he hUV 1 u
  simp only [wkpWeightTwo, hV, hG, hH]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_H2_isometric_pullback
