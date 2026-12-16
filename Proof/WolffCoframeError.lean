import Proof.WolffCoframeAdjoint
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The scaled rectangular derivatives are all controlled by the
coframe H² norm. Commutation identifies the two mixed readings. -/
theorem coframeScaledH2Norm_controls_derivatives (X Y : Module.End ℝ V) (h : ℝ) (hh : 0 ≤ h)
    (hXY : Commute X Y) (v : V) :
    let T : Fin 2 → Module.End ℝ V := ![h • X, h • Y]
    let H := coframeScaledH2Norm X Y h v
    ‖v‖ ≤ H ∧ (∀ i, ‖T i v‖ ≤ H) ∧ (∀ i j, ‖(T i * T j) v‖ ≤ H) := by
  intro T H
  have hTerm (a : ℝ) (ha : 0 ≤ a)
      (ha' : a ^ 2 ≤ ‖v‖ ^ 2 + h ^ 2 * (‖X v‖ ^ 2 + ‖Y v‖ ^ 2) +
        h ^ 4 * (‖(X ^ 2) v‖ ^ 2 + ‖(X * Y) v‖ ^ 2 + ‖(Y ^ 2) v‖ ^ 2)) :
      a ≤ H := (Real.le_sqrt ha (by positivity)).2 ha'
  have hx₀ := sq_nonneg ‖v‖
  have hx₁ := mul_nonneg (sq_nonneg h) (sq_nonneg ‖X v‖)
  have hy₁ := mul_nonneg (sq_nonneg h) (sq_nonneg ‖Y v‖)
  have hx₂ := mul_nonneg (show 0 ≤ h ^ 4 by positivity) (sq_nonneg ‖(X ^ 2) v‖)
  have hxy := mul_nonneg (show 0 ≤ h ^ 4 by positivity) (sq_nonneg ‖(X * Y) v‖)
  have hy₂ := mul_nonneg (show 0 ≤ h ^ 4 by positivity) (sq_nonneg ‖(Y ^ 2) v‖)
  refine ⟨hTerm _ (norm_nonneg _) (by nlinarith only [hx₁, hy₁, hx₂, hxy, hy₂]), ?_, ?_⟩
  · intro i
    fin_cases i
    · change ‖(h • X) v‖ ≤ H
      rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      exact hTerm _ (by positivity) (by nlinarith only [hx₀, hy₁, hx₂, hxy, hy₂])
    · change ‖(h • Y) v‖ ≤ H
      rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      exact hTerm _ (by positivity) (by nlinarith only [hx₀, hx₁, hx₂, hxy, hy₂])
  · intro i j
    have hScale (P Q : Module.End ℝ V) :
        ‖((h • P) * (h • Q)) v‖ = h ^ 2 * ‖(P * Q) v‖ := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← pow_two,
        LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
    fin_cases i <;> fin_cases j
    · change ‖((h • X) * (h • X)) v‖ ≤ H
      rw [hScale, ← pow_two]
      exact hTerm _ (by positivity) (by nlinarith only [hx₀, hx₁, hy₁, hxy, hy₂])
    · change ‖((h • X) * (h • Y)) v‖ ≤ H
      rw [hScale]
      exact hTerm _ (by positivity) (by nlinarith only [hx₀, hx₁, hy₁, hx₂, hy₂])
    · change ‖((h • Y) * (h • X)) v‖ ≤ H
      rw [hScale, ← hXY.eq]
      exact hTerm _ (by positivity) (by nlinarith only [hx₀, hx₁, hy₁, hx₂, hy₂])
    · change ‖((h • Y) * (h • Y)) v‖ ≤ H
      rw [hScale, ← pow_two]
      exact hTerm _ (by positivity) (by nlinarith only [hx₀, hx₁, hy₁, hx₂, hxy])

/-- Conjugation replaces each scaled derivative by the derivative minus
multiplication by the derivative of the weight. The order-two term uses
the exact commutator with that multiplier. -/
theorem coframeShiftedDerivatives_mul
    (Tᵢ Tⱼ dᵢ dⱼ dᵢⱼ : Module.End ℝ V)
    (hComm : Tᵢ * dⱼ - dⱼ * Tᵢ = dᵢⱼ) :
    (Tᵢ - dᵢ) * (Tⱼ - dⱼ) =
      ((Tᵢ * Tⱼ - dⱼ * Tᵢ) - dᵢ * Tⱼ) + (dᵢ * dⱼ - dᵢⱼ) := by
  rw [sub_mul, mul_sub, mul_sub, sub_eq_iff_eq_add.mp hComm]
  abel

/-- Bound the conjugated scaled perturbation when the coefficient
multipliers are O(h), and the first two scaled derivatives of the weight
are bounded by one. The result measures the unscaled operator error. -/
theorem coframeConjugatedPerturbation_norm_le
    (X Y : Module.End ℝ V) (h : ℝ) (hh : 0 < h) (hXY : Commute X Y)
    (r₂ : Fin 2 → Fin 2 → Module.End ℝ V) (r₁ d : Fin 2 → Module.End ℝ V)
    (r₀ : Module.End ℝ V) (d' : Fin 2 → Fin 2 → Module.End ℝ V)
    (C : ℝ) (hC : 0 ≤ C)
    (hr₂ : ∀ i j w, ‖r₂ i j w‖ ≤ C * h * ‖w‖)
    (hr₁ : ∀ i w, ‖r₁ i w‖ ≤ C * h * ‖w‖)
    (hr₀ : ∀ w, ‖r₀ w‖ ≤ C * h * ‖w‖)
    (hd : ∀ i w, ‖d i w‖ ≤ ‖w‖)
    (hd' : ∀ i j w, ‖d' i j w‖ ≤ ‖w‖)
    (hComm : let T : Fin 2 → Module.End ℝ V := ![h • X, h • Y]
      ∀ i j, T i * d j - d j * T i = d' i j) (v : V) :
    let T : Fin 2 → Module.End ℝ V := ![h • X, h • Y]
    ‖((h ^ 2)⁻¹ • coframePerturbation (fun i => T i - d i) r₂ r₁ r₀) v‖ ≤
      25 * C / h * coframeScaledH2Norm X Y h v := by
  intro T
  let H := coframeScaledH2Norm X Y h v
  obtain ⟨hV, hT, hTT⟩ := coframeScaledH2Norm_controls_derivatives X Y h hh.le hXY v
  have h₁ (i : Fin 2) : ‖(T i - d i) v‖ ≤ 2 * H := by
    simp only [LinearMap.sub_apply]
    exact (norm_sub_le _ _).trans (by linarith only [hT i, (hd i v).trans hV])
  have h₂ (i j : Fin 2) : ‖((T i - d i) * (T j - d j)) v‖ ≤ 5 * H := by
    rw [coframeShiftedDerivatives_mul _ _ _ _ _ (hComm i j)]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp]
    have hA := ((norm_sub_le (T i (T j v) - d j (T i v)) (d i (T j v))).trans
      (add_le_add_left (norm_sub_le _ _) _))
    have hB := norm_sub_le (d i (d j v)) (d' i j v)
    have hTT' : ‖T i (T j v)‖ ≤ H := hTT i j
    have hdT₁ : ‖d j (T i v)‖ ≤ H := (hd j _).trans (hT i)
    have hdT₂ : ‖d i (T j v)‖ ≤ H := (hd i _).trans (hT j)
    have hdd : ‖d i (d j v)‖ ≤ H := (hd i _).trans ((hd j _).trans hV)
    have hd'V : ‖d' i j v‖ ≤ H := (hd' i j _).trans hV
    refine (norm_add_le _ _).trans ?_
    simp only [T] at hA hB hTT' hdT₁ hdT₂ ⊢
    linarith only [hA, hB, hTT', hdT₁, hdT₂, hdd, hd'V]
  have hPos : 0 ≤ C * h := mul_nonneg hC hh.le
  have h₀' : ‖r₀ v‖ ≤ C * h * H := (hr₀ v).trans (mul_le_mul_of_nonneg_left hV hPos)
  have h₁' (i : Fin 2) : ‖r₁ i ((T i - d i) v)‖ ≤ C * h * (2 * H) :=
    (hr₁ i _).trans (mul_le_mul_of_nonneg_left (h₁ i) hPos)
  have h₂' (i j : Fin 2) :
      ‖r₂ i j ((T i - d i) ((T j - d j) v))‖ ≤ C * h * (5 * H) :=
    (hr₂ i j _).trans (mul_le_mul_of_nonneg_left (h₂ i j) hPos)
  have hF :
      ‖coframePerturbation (fun i => T i - d i) r₂ r₁ r₀ v‖ ≤ 25 * C * h * H := by
    simp only [coframePerturbation, LinearMap.add_apply,
      mul_apply_eq_comp, Fin.sum_univ_two]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) (le_refl _)).trans
    apply (add_le_add (add_le_add (norm_add_le _ _) (norm_add_le _ _)) (le_refl _)).trans
    apply (add_le_add (add_le_add (add_le_add (norm_add_le _ _) (norm_add_le _ _)) (le_refl _))
      (le_refl _)).trans
    linarith only [h₂' 0 0, h₂' 0 1, h₂' 1 0, h₂' 1 1, h₁' 0, h₁' 1, h₀']
  rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left hF (by positivity)).trans_eq
  change (h ^ 2)⁻¹ * (25 * C * h * H) = 25 * C / h * H
  field_simp [hh.ne']

#print axioms coframeConjugatedPerturbation_norm_le

end PLaplaceGenus.Wolff
