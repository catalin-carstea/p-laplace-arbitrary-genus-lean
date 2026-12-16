import Proof.WolffCellShift
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open scoped ContDiff Interval

namespace PLaplaceGenus.Wolff

theorem shiftedCellOperator_const_mul {p : ℝ} (hp : 1 < p) (θ c : ℝ)
    {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (s : ℝ) :
    shiftedCellOperator hp θ (fun s => c * u s) s =
      c * shiftedCellOperator hp θ u s := by
  let v (t : ℝ) := u (t - θ)
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := hu.comp (contDiff_id.sub contDiff_const)
  have he : (fun t => v (t + θ)) = u := by
    funext t
    simp [v]
  have hec : (fun t => c * v (t + θ)) = fun t => c * u t := by
    funext t
    simp [v]
  rw [← hec, shiftedCellOperator_translate hp θ (fun t => c * v t),
    cellOperator_const_mul hp c v hv, ← shiftedCellOperator_translate hp θ v, he]

theorem shiftedCellPair_const_mul_left {p : ℝ} (hp : 1 < p) (θ c : ℝ) (u v : ℝ → ℝ) :
    shiftedCellPair hp θ (fun t => c * u t) v = c * shiftedCellPair hp θ u v := by
  unfold shiftedCellPair
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  ring

/-- The complementary component for the actual translated Gram projection. -/
noncomputable def jointShiftedComplement {P : Type*} {p : ℝ} (hp : 1 < p)
    (θ : P → ℝ) (F : P × ℝ → ℝ) : P × ℝ → ℝ :=
  jointCellTranslate θ (jointNormalize hp (jointCellTranslate (-θ) F))

/-- Solve the projected cell equation with the exact homogeneity factor
in the derivative of the radial flux. -/
theorem exists_scaled_joint_shifted_cell_corrector
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : ℝ} (hp : 1 < p)
    (b θ : P → ℝ) (F : P × ℝ → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hper : ∀ q : P, Function.Periodic (fun s => F (q,s)) (period p)) :
    ∃ R : P × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) R ∧
      ∀ q : P, Function.Periodic (fun s => R (q,s)) (period p) ∧
        (∀ s, Real.exp (b q) ^ (p - 2) * shiftedCellOperator hp (θ q) (fun t => R (q,t)) s =
          -jointShiftedComplement hp θ F (q,s)) ∧
        shiftedCellPair hp (θ q) (fun s => R (q,s)) (fun s => profile hp (s + θ q)) = 0 ∧
        shiftedCellPair hp (θ q) (fun s => R (q,s)) (fun s => velocity hp (s + θ q)) = 0 := by
  let S := jointNormalize hp (jointCellTranslate (-θ) F)
  let U := jointCellTranslate θ (jointNormalizedVariation hp S)
  let a (q : P) := Real.exp (b q) ^ (p - 2)
  let c (q : P) := -(a q)⁻¹
  obtain ⟨hU, he⟩ := joint_shifted_projected_cell_corrector hp θ F hθ hF hper
  change ContDiff ℝ (⊤ : ℕ∞) U at hU
  have ha : ∀ q, 0 < a q := fun q => Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hA : ContDiff ℝ (⊤ : ℕ∞) a :=
    hb.exp.rpow_const_of_ne (fun q => (Real.exp_pos (b q)).ne')
  have hc : ContDiff ℝ (⊤ : ℕ∞) c := (hA.inv fun q => (ha q).ne').neg
  let R (z : P × ℝ) := c z.1 * U z
  refine ⟨R, (hc.comp contDiff_fst).mul hU, fun q => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro s
    change c q * U (q,s + period p) = c q * U (q,s)
    exact congrArg (fun x => c q * x) ((he q).1 s)
  · intro s
    have hu : ContDiff ℝ (⊤ : ℕ∞) (fun t => U (q,t)) :=
      hU.comp (contDiff_const.prodMk contDiff_id)
    change a q * shiftedCellOperator hp (θ q) (fun t => c q * U (q,t)) s = _
    rw [shiftedCellOperator_const_mul hp (θ q) (c q) hu s, (he q).2.1 s, ← mul_assoc]
    have hunit : a q * c q = -1 := by dsimp [c]; rw [mul_neg, mul_inv_cancel₀ (ha q).ne']
    rw [hunit, neg_one_mul]
    rfl
  · change shiftedCellPair hp (θ q) (fun t => c q * U (q,t)) _ = _
    rw [shiftedCellPair_const_mul_left, (he q).2.2.1, mul_zero]
  · change shiftedCellPair hp (θ q) (fun t => c q * U (q,t)) _ = _
    rw [shiftedCellPair_const_mul_left, (he q).2.2.2, mul_zero]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_scaled_joint_shifted_cell_corrector
