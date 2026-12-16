import ChartFluxMovingFrameSign

noncomputable section

open Matrix
open scoped Matrix InnerProductSpace

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The image of the positively directed tangent of the flat face and its
outward unit normal form the developed boundary frame. -/
theorem exists_developedFaceFrame {P : Mat₂} (hP : 0 < P.det) :
    ∃ (ℓ : ℝ) (b : OrthonormalBasis (Fin 2) ℝ E), 0 < ℓ ∧
      ℓ ^ 2 = P 0 1 ^ 2 + P 1 1 ^ 2 ∧
      WithLp.ofLp (b 0) = ![-P 1 1 / ℓ, P 0 1 / ℓ] ∧
      WithLp.ofLp (b 1) = ![-P 0 1 / ℓ, -P 1 1 / ℓ] := by
  let ℓ := Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)
  have hsq : 0 < P 0 1 ^ 2 + P 1 1 ^ 2 := by
    by_contra! h
    have ha : P 0 1 = 0 := by nlinarith [sq_nonneg (P 1 1)]
    have hb : P 1 1 = 0 := by nlinarith [sq_nonneg (P 0 1)]
    simp [Matrix.det_fin_two, ha, hb] at hP
  have hℓ : 0 < ℓ := Real.sqrt_pos.2 hsq
  have hℓsq : ℓ ^ 2 = P 0 1 ^ 2 + P 1 1 ^ 2 := Real.sq_sqrt hsq.le
  let v : Fin 2 → E := ![WithLp.toLp 2 ![-P 1 1 / ℓ, P 0 1 / ℓ],
    WithLp.toLp 2 ![-P 0 1 / ℓ, -P 1 1 / ℓ]]
  have hn (a b : ℝ) (hab : a ^ 2 + b ^ 2 = ℓ ^ 2) :
      a / ℓ * (a / ℓ) + b / ℓ * (b / ℓ) = 1 := by
    calc
      _ = (a ^ 2 + b ^ 2) / ℓ ^ 2 := by ring
      _ = 1 := by rw [hab, div_self (pow_ne_zero _ hℓ.ne')]
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · change ⟪v 0, v 0⟫_ℝ = 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        show v 0 = WithLp.toLp 2 ![-P 1 1 / ℓ, P 0 1 / ℓ] from rfl]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hn (-(P 1 1)) (P 0 1) (by rw [neg_sq, hℓsq, add_comm])
    · simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
    · simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
    · change ⟪v 1, v 1⟫_ℝ = 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        show v 1 = WithLp.toLp 2 ![-P 0 1 / ℓ, -P 1 1 / ℓ] from rfl]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hn (-(P 0 1)) (-(P 1 1)) (by rw [neg_sq, neg_sq, hℓsq])
  have hspan := horth.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  let b := OrthonormalBasis.mk horth hspan.ge
  have hb : ⇑b = v := OrthonormalBasis.coe_mk horth hspan.ge
  exact ⟨ℓ, b, hℓ, hℓsq, congrArg (fun f : Fin 2 → E => WithLp.ofLp (f 0)) hb,
    congrArg (fun f : Fin 2 → E => WithLp.ofLp (f 1)) hb⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_developedFaceFrame
