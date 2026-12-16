import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.W1p.Symmetry

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000

open MeasureTheory Set TopologicalSpace InnerProductSpace TauCeti
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- If the tangential first derivative has (m+1) Sobolev orders and the normal
second derivative has (m), the original section has (m+2) orders. The mixed
derivative is recovered by commuting weak differentiation. -/
theorem planar_exists_sobolev_order_of_tangent_and_normal_second
    {Ω : Opens E} (u : W1p volume Ω 2) (m : ℕ)
    (j k : Fin 2) (hjk : j ≠ k) (T : Wkp volume Ω 2 (m + 1)) (N : Wkp volume Ω 2 m)
    (hT : HasWeakLineDerivOn volume Ω (W1p.value u) (Wkp.value (m + 1) T)
      (EuclideanSpace.basisFun (Fin 2) ℝ j))
    (hN : HasWeakLineDerivOn volume Ω
      (fun x => ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin 2) ℝ k⟫_ℝ)
      (Wkp.value m N) (EuclideanSpace.basisFun (Fin 2) ℝ k)) :
    ∃ V : Wkp volume Ω 2 (m + 2), Wkp.value (m + 2) V = W1p.value u := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let μ := (volume : Measure E).restrict (Ω : Set E)
  let dn : Lp ℝ 2 μ := (innerSL ℝ (b k)).compLp (μ := μ) (W1p.gradient u)
  have hdn : (dn : E → ℝ) =ᵐ[volume.restrict Ω] fun x => ⟪W1p.gradient u x, b k⟫_ℝ := by
    filter_upwards [(innerSL ℝ (b k)).coeFn_compLp (μ := μ) (W1p.gradient u)] with x hx
    change ((innerSL ℝ (b k)).compLp (μ := μ) (W1p.gradient u)) x = _
    rw [hx, innerSL_apply_apply, real_inner_comm]
  have hDt := (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b j)
  have hT' : (Wkp.value (m + 1) T : E → ℝ) =ᵐ[volume.restrict Ω]
      fun x => ⟪W1p.gradient u x, b j⟫_ℝ := by
    simpa only [innerSL_apply_apply] using hT.ae_eq hDt
  obtain ⟨C, hC⟩ := Wkp.exists_hasWeakLineDerivOn_value m T (b k)
  have hC' : HasWeakLineDerivOn volume Ω (fun x => ⟪W1p.gradient u x, b j⟫_ℝ)
      (Wkp.value m C) (b k) := hC.congr_ae hT'
  have hmix := W1p.hasWeakLineDerivOn_inner_gradient_comm hC'
  have halts : ∀ i : Fin 2, i = j ∨ i = k := by
    intro i
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | simp
  obtain ⟨D, hD⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b dn m (fun i => by
    rcases halts i with rfl | rfl
    · exact ⟨C, hmix.congr_ae hdn.symm⟩
    · exact ⟨N, hN.congr_ae hdn.symm⟩)
  have hdu : HasWeakLineDerivOn volume Ω (W1p.value u) (Wkp.value (m + 1) D) (b k) := by
    rw [hD]
    exact ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b k)).congr_ae_deriv (by
      simpa only [innerSL_apply_apply] using hdn.symm)
  apply Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b (W1p.value u) (m + 1)
  intro i
  rcases halts i with rfl | rfl
  · exact ⟨T, hT⟩
  · exact ⟨D, hdu⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.planar_exists_sobolev_order_of_tangent_and_normal_second
