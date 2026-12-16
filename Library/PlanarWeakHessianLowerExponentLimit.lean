import PlanarW12FromLines
import PlanarW2FromGradientComponents
import WeakLineDerivativeLowerExponentLimit
import L2LowerExponentLimit
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Filter Set MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal Topology InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := ChartPlane
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 6100000 in
/-- An actual strong W¹,p limit of uniformly H² potentials has the same
underlying potential and a full weak H² jet on the patch. -/
theorem exists_actual_Wkp_two_of_tendsto_lowerExponent
    {U : Opens E} [IsFiniteMeasure ((Vol).restrict (U : Set E))]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≤ 2)
    (u : W1p Vol U p) (w : ℕ → Wkp Vol U 2 2)
    (hlim : Tendsto (fun n => W1p.ofExponentLEL hp (Wkp.firstOrder 1 (w n))) atTop (𝓝 u))
    {C : ℝ} (hC : 0 ≤ C)
    (hval : ∀ n, ‖Wkp.value 2 (w n)‖ ≤ C)
    (hgrad : ∀ n, ‖W1p.gradient (Wkp.firstOrder 1 (w n))‖ ≤ C)
    (hHess : ∀ n, ‖Wkp.iteratedGradient 1 (w n)‖ ≤ C) :
    ∃ v : Wkp Vol U 2 2, W1p.ofExponentLEL hp (Wkp.firstOrder 1 v) = u := by
  let ν := (Vol).restrict (U : Set E)
  let v := fun n => Wkp.firstOrder 1 (w n)
  let L₀ := Lp.ofExponentLEL (ν := ν) ℝ ℝ hp
  let L₁ := Lp.ofExponentLEL (ν := ν) ℝ E hp
  let a := W1p.gradient u
  let f := W1p.value u
  have hF : Tendsto (fun n => L₀ (W1p.value (v n))) atTop (𝓝 f) := by
    have h := (W1p.valueL (mu := Vol) (Omega := U) (p := p)).continuous.continuousAt.tendsto.comp hlim
    change Tendsto (fun n => W1p.value (W1p.ofExponentLEL hp (v n))) atTop (𝓝 f) at h
    simpa only [W1p.value_ofExponentLEL] using h
  have hA : Tendsto (fun n => L₁ (W1p.gradient (v n))) atTop (𝓝 a) := by
    have h := (W1p.gradientL (mu := Vol) (Omega := U) (p := p)).continuous.continuousAt.tendsto.comp hlim
    change Tendsto (fun n => W1p.gradient (W1p.ofExponentLEL hp (v n))) atTop (𝓝 a) at h
    simpa only [W1p.gradient_ofExponentLEL] using h
  have hE0 (n : ℕ) : eLpNorm (L₀ (W1p.value (v n)) : E → ℝ) 2 ν ≤ ENNReal.ofReal C := by
    rw [Lp.coeFn_ofExponentLEL, ← Lp.eNorm_def, Wkp.value_firstOrder, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hval n)
  have hE1 (n : ℕ) : eLpNorm (L₁ (W1p.gradient (v n)) : E → E) 2 ν ≤ ENNReal.ofReal C := by
    rw [Lp.coeFn_ofExponentLEL, ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hgrad n)
  obtain ⟨f₂, _⟩ := memLp_two_of_tendsto_Lp_and_norm_bound hF ENNReal.ofReal_ne_top hE0
  obtain ⟨a₂, _⟩ := memLp_two_of_tendsto_Lp_and_norm_bound hA ENNReal.ofReal_ne_top hE1
  have hJet : HasWeakFDerivOn Vol U (f₂.toLp _) (fun x => innerSL ℝ (a₂.toLp _ x)) := by
    refine ((W1p.hasWeakFDerivOn u).congr_ae f₂.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [a₂.coeFn_toLp] with x hx
    rw [hx]
  let z := W1p.mk (f₂.toLp _) (a₂.toLp _) hJet
  have hzu : W1p.ofExponentLEL hp z = u := by
    apply W1p.ext_value
    apply Lp.ext
    rw [W1p.value_ofExponentLEL, W1p.value_mk, Lp.coeFn_ofExponentLEL]
    exact f₂.coeFn_toLp
  let π (i : Fin 2) := innerSL ℝ (e i)
  have hπ (i : Fin 2) (x : E) : π i x = x i := EuclideanSpace.basisFun_inner (Fin 2) ℝ x i
  have hComp (i : Fin 2) : ∃ q : W1p Vol U 2, (W1p.value q : E → ℝ) =ᵐ[ν] fun x => W1p.gradient z x i := by
    let P := (π i).compLpL p ν
    let L := fun n => P (L₁ (W1p.gradient (v n)))
    let f₀ := P a
    have hL : Tendsto L atTop (𝓝 f₀) := P.continuous.continuousAt.tendsto.comp hA
    let Q (j : Fin 2) := (π i).comp (ContinuousLinearMap.apply ℝ E (e j))
    let d (j : Fin 2) (n : ℕ) := (Q j).compLpL 2 ν (Wkp.iteratedGradient 1 (w n))
    have hD (j : Fin 2) (n : ℕ) : HasWeakLineDerivOn Vol U (L n) (d j n) (e j) := by
      have h := Wkp.hasWeakFDerivOn_iteratedGradient 0 (w n)
      rw [← Wkp.gradient_firstOrder_one] at h
      have h₁ := (h.hasWeakLineDerivOn (e j)).clm_comp (π i)
      have hfEq : (L n : E → ℝ) =ᵐ[ν] fun x => π i (W1p.gradient (v n) x) := by
        have hL' := (π i).coeFn_compLpL (L₁ (W1p.gradient (v n)))
        rw [Lp.coeFn_ofExponentLEL] at hL'
        exact hL'
      exact (h₁.congr_ae hfEq.symm).congr_ae_deriv
        ((Q j).coeFn_compLpL (Wkp.iteratedGradient 1 (w n))).symm
    have hQ (j : Fin 2) : ‖Q j‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro D
      change ‖inner ℝ (e i) (D (e j))‖ ≤ 1 * ‖D‖
      have h := norm_inner_le_norm (𝕜 := ℝ) (e i) (D (e j))
      have hD := D.le_opNorm (e j)
      rw [OrthonormalBasis.norm_eq_one, one_mul] at h
      rw [OrthonormalBasis.norm_eq_one, mul_one] at hD
      exact (h.trans hD).trans_eq (one_mul _).symm
    have hBd (j : Fin 2) (n : ℕ) : ‖d j n‖ ≤ C := by
      have hOp := (Q j).norm_compLpL_le (p := (2 : ℝ≥0∞)) (μ := ν)
      exact (((Q j).compLpL 2 ν).le_opNorm (Wkp.iteratedGradient 1 (w n))).trans
        ((mul_le_mul (hOp.trans (hQ j)) (hHess n) (norm_nonneg _) zero_le_one).trans_eq (one_mul C))
    choose d₂ hd₂ hWeak using fun j => exists_weakLineDeriv_two_of_tendsto_Lp hL (e j) hC (hBd j) (hD j)
    have hFae : (f₀ : E → ℝ) =ᵐ[ν] fun x => W1p.gradient z x i := by
      rw [W1p.gradient_mk]
      filter_upwards [(π i).coeFn_compLpL a, a₂.coeFn_toLp] with x hx hy
      rw [hx, hy, hπ]
    have hFp : MemLp (f₀ : E → ℝ) 2 ν :=
      (((π i).comp_memLp' (Lp.memLp (W1p.gradient z))).ae_eq
        (Eventually.of_forall fun x => hπ i _)).ae_eq hFae.symm
    obtain ⟨q, hq⟩ := exists_planar_W12_of_weakLines hFp (fun j => Lp.memLp (d₂ j)) hWeak
    exact ⟨q, hq.trans hFae⟩
  obtain ⟨q₀, hq₀⟩ := hComp 0
  obtain ⟨q₁, hq₁⟩ := hComp 1
  have hpair : (fun x => boundaryPairToChart (W1p.value q₀ x) (W1p.value q₁ x)) =ᵐ[ν]
      W1p.gradient z := by
    filter_upwards [hq₀, hq₁] with x hx hy
    rw [hx, hy]
    apply chartToNormalPlane.injective
    simp only [boundaryPairToChart, LinearIsometryEquiv.apply_symm_apply]
    rfl
  obtain ⟨W, hW⟩ := exists_Wkp_two_of_planar_gradient_components z q₀ q₁ hpair
  exact ⟨W, hW ▸ hzu⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_actual_Wkp_two_of_tendsto_lowerExponent
