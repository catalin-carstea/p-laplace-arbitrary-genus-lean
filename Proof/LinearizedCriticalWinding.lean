import Proof.OrientedComplexFrameWinding
import Mathlib.Analysis.Calculus.FDeriv.Basic

noncomputable section

open Filter Set Metric unitInterval
open scoped Topology

namespace PLaplaceGenus

private theorem circleTurn_neg_one_coe (t : I) :
    (circleTurn (-1) t : ℂ) = star (circleTurn 1 t : ℂ) := by
  have he : circleTurn (-1) t = (circleTurn 1 t)⁻¹ := by
    change Circle.exp (((-1 : ℤ) : ℝ) * (2 * Real.pi) * (t : ℝ)) =
      (Circle.exp (((1 : ℤ) : ℝ) * (2 * Real.pi) * (t : ℝ)))⁻¹
    rw [← Circle.exp_neg]
    congr 1
    push_cast
    ring
  rw [he, Circle.coe_inv_eq_conj, Complex.star_def]

/-- A nondegenerate zero has the winding of its derivative on every
sufficiently small positively parametrized circle. -/
theorem exists_linearizedCritical_winding {F : ℂ → ℂ} (hF : Continuous F) (hzero : F 0 = 0)
    {D : ℂ →L[ℝ] ℂ} (hD : HasFDerivAt F D 0) (hdet : (complexRealJacobian D).det ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      let f : C(I,ℂ) := ⟨fun t => F (r • (circleTurn 1 t : ℂ)),
        hF.comp ((continuous_subtype_val.comp (circleTurn 1).continuous).const_smul r)⟩
      ∃ (hf : f 0 = f 1) (hn : ∀ t, f t ≠ 0),
        circleWinding (normalizedComplexLoop f hf hn) =
          if 0 < (complexRealJacobian D).det then 1 else -1 := by
  let a := complexLinearPart D
  let b := complexAntilinearPart D
  have hdet' : (complexRealJacobian D).det = ‖a‖^2 - ‖b‖^2 :=
    complexRealJacobian_det_eq_norm_parts D
  have hne : ‖a‖ ≠ ‖b‖ := by intro he; exact hdet (by rw [hdet',he,sub_self])
  let m : ℤ := if 0 < (complexRealJacobian D).det then 1 else -1
  let A := if 0 < (complexRealJacobian D).det then a else b
  let B := if 0 < (complexRealJacobian D).det then b else a
  have hdom : ‖B‖ < ‖A‖ := by
    by_cases hp : 0 < (complexRealJacobian D).det
    · simpa only [A,B,hp,ite_true] using
        (sq_lt_sq₀ (norm_nonneg b) (norm_nonneg a)).mp (sub_pos.mp (hdet' ▸ hp))
    · have hm : (complexRealJacobian D).det < 0 := lt_of_le_of_ne (le_of_not_gt hp) hdet
      simpa only [A,B,hp,ite_false] using
        (sq_lt_sq₀ (norm_nonneg a) (norm_nonneg b)).mp (sub_neg.mp (hdet' ▸ hm))
  have hA : A ≠ 0 := norm_pos_iff.mp ((norm_nonneg B).trans_lt hdom)
  let δ := (‖A‖ - ‖B‖) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hdom)
  have hlo : ∀ᶠ z : ℂ in 𝓝 0, ‖F z - D z‖ ≤ δ * ‖z‖ := by
    simpa only [hzero, sub_zero] using (Asymptotics.isLittleO_iff.mp hD.isLittleO) hδ
  obtain ⟨R,hR,hradius⟩ := Metric.eventually_nhds_iff_ball.mp hlo
  refine ⟨R,hR,fun r hr hrR => ?_⟩
  intro f
  have hf : f 0 = f 1 := by
    change F (r • ((circleTurn 1 0 : Circle) : ℂ)) = F (r • ((circleTurn 1 1 : Circle) : ℂ))
    rw [Path.source,Path.target]
  let c := normalizeComplex A hA
  have hC (t : I) :
      ((r * ‖A‖ : ℝ) : ℂ) * (((Path.refl c).mul (circleTurn m)) t : ℂ) =
        (r : ℂ) * A * ((circleTurn m t : Circle) : ℂ) := by
    change ((r*‖A‖ : ℝ) : ℂ) * ((c : ℂ) * ((circleTurn m t : Circle) : ℂ)) = _
    rw [coe_normalizeComplex]
    push_cast
    field_simp [(norm_pos_iff.mpr hA).ne']
  have hnorm (t : I) : ‖r • (circleTurn 1 t : ℂ)‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg hr.le,Circle.norm_coe,mul_one]
  have hT (t : I) :
      ‖D (r • (circleTurn 1 t : ℂ)) - (r : ℂ) * A * (circleTurn m t : ℂ)‖ = r * ‖B‖ := by
    rw [map_smul, complex_parts_apply]
    change ‖(r : ℂ) * (a*(circleTurn 1 t : ℂ)+b*star (circleTurn 1 t : ℂ)) -
      (r : ℂ) * A * (circleTurn m t : ℂ)‖ = _
    by_cases hp : 0 < (complexRealJacobian D).det
    · rw [show A=a by simp [A,hp], show B=b by simp [B,hp], show m=1 by simp [m,hp],
        show (r : ℂ) * (a*(circleTurn 1 t : ℂ)+b*star (circleTurn 1 t : ℂ)) -
          (r : ℂ) * a * (circleTurn 1 t : ℂ) = (r : ℂ) * b * star (circleTurn 1 t : ℂ) by ring]
      simp [Real.norm_of_nonneg hr.le, Circle.norm_coe]
    · rw [show A=b by simp [A,hp], show B=a by simp [B,hp], show m=-1 by simp [m,hp],
        circleTurn_neg_one_coe,
        show (r : ℂ) * (a*(circleTurn 1 t : ℂ)+b*star (circleTurn 1 t : ℂ)) -
          (r : ℂ) * b * star (circleTurn 1 t : ℂ) = (r : ℂ) * a * (circleTurn 1 t : ℂ) by ring]
      simp [Real.norm_of_nonneg hr.le, Circle.norm_coe]
  have happ (t : I) : ‖f t - ((r * ‖A‖ : ℝ) : ℂ) *
      (((Path.refl c).mul (circleTurn m)) t : ℂ)‖ < r * ‖A‖ := by
    let x : ℂ := r • (circleTurn 1 t : ℂ)
    let w : ℂ := (r : ℂ) * A * (circleTurn m t : ℂ)
    have hx : x ∈ ball 0 R := by rw [mem_ball,dist_zero_right]; exact (hnorm t) ▸ hrR
    have he := hradius x hx
    change ‖F x - D x‖ ≤ _ at he
    rw [show ‖x‖ = r from hnorm t] at he
    rw [hC]
    change ‖F x - w‖ < _
    calc
      _ ≤ ‖F x - D x‖ + ‖D x - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ*r + r*‖B‖ := add_le_add he (hT t).le
      _ < _ := by dsimp [δ]; nlinarith [mul_pos hr (sub_pos.mpr hdom)]
  exact ⟨hf,winding_complex_loop_of_approximating_turn
    (mul_pos hr (norm_pos_iff.mpr hA)) c m f hf happ⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_linearizedCritical_winding
