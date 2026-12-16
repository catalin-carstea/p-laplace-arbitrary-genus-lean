import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
open Set
open scoped InnerProductSpace NNReal

namespace PLaplaceGenus

/-- A bounded-below factor into a Hilbert space gives a unique weak solution
for any bounded scalar forcing on the original Banach space. -/
theorem existsUnique_hilbertFactored_weakSolution
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : X →L[ℝ] H) (C : ℝ≥0) (hA : ∀ x, ‖x‖ ≤ (C : ℝ) * ‖A x‖)
    (f : X →L[ℝ] ℝ) :
    ∃ u : X, (∀ v : X, ⟪A u, A v⟫_ℝ = f v) ∧ ‖u‖ ≤ (C : ℝ) ^ 2 * ‖f‖ ∧
      ∀ w : X, (∀ v : X, ⟪A w, A v⟫_ℝ = f v) → w = u := by
  let N := A.toLinearMap.range
  have ha := A.antilipschitz_of_bound hA
  have hN : IsClosed (N : Set H) := ha.isClosed_range A.uniformContinuous
  let : CompleteSpace N := hN.completeSpace_coe
  have hi : Function.Injective A.rangeRestrict := fun x y h =>
    ha.injective (congrArg (fun v : N => (v : H)) h)
  have hs : Function.Surjective A.rangeRestrict := by
    intro v
    obtain ⟨u, hu⟩ := v.property
    exact ⟨u, Subtype.ext hu⟩
  let e : X ≃L[ℝ] N := ContinuousLinearEquiv.ofBijective A.rangeRestrict
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  let ℓ := f.comp e.symm.toContinuousLinearMap
  let y := (InnerProductSpace.toDual ℝ N).symm ℓ
  let u := e.symm y
  have hu (v : X) : ⟪A u, A v⟫_ℝ = f v := by
    change ⟪e u, e v⟫_ℝ = f v
    rw [show e u = y from e.apply_symm_apply y, ← InnerProductSpace.toDual_apply_apply,
      show InnerProductSpace.toDual ℝ N y = ℓ from (InnerProductSpace.toDual ℝ N).apply_symm_apply ℓ]
    simp [ℓ]
  have hbound : ‖A u‖ ≤ (C : ℝ) * ‖f‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (A u)) with h0 | hp
    · rw [← h0]
      exact mul_nonneg C.coe_nonneg (norm_nonneg f)
    · have h : ‖A u‖ ^ 2 ≤ ‖f‖ * ((C : ℝ) * ‖A u‖) := by
        calc
          ‖A u‖ ^ 2 = f u := (real_inner_self_eq_norm_sq (A u)).symm.trans (hu u)
          _ ≤ ‖f u‖ := le_abs_self _
          _ ≤ ‖f‖ * ‖u‖ := f.le_opNorm u
          _ ≤ _ := mul_le_mul_of_nonneg_left (hA u) (norm_nonneg f)
      by_contra! hlt
      nlinarith [mul_pos hp (sub_pos.mpr hlt)]
  have huNorm : ‖u‖ ≤ (C : ℝ) ^ 2 * ‖f‖ := by
    exact (hA u).trans ((mul_le_mul_of_nonneg_left hbound C.coe_nonneg).trans_eq (by ring))
  refine ⟨u, hu, huNorm, ?_⟩
  intro v hv
  have hz : ⟪A (v - u), A (v - u)⟫_ℝ = 0 := by
    calc
      _ = ⟪A v - A u, A (v - u)⟫_ℝ := by rw [map_sub]
      _ = 0 := by rw [inner_sub_left, hu (v - u), hv (v - u), sub_self]
  have hzero : A (v - u) = 0 := inner_self_eq_zero.mp hz
  exact sub_eq_zero.mp (ha.injective (hzero.trans A.map_zero.symm))

-- This formulation keeps the concrete chart flux out of higher-order
-- definitional equality problems at the Riesz step.
theorem existsUnique_weakSolution_of_hilbert_factors
    {U H Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : U →L[ℝ] Y) (B : U → U → ℝ) (A : U →L[ℝ] H) (C : ℝ≥0)
    (hA : ∀ u : U, T u = 0 → ‖u‖ ≤ (C : ℝ) * ‖A u‖)
    (hB : ∀ u v : U, ⟪A u, A v⟫_ℝ = B u v) :
    ∀ f : T.ker →L[ℝ] ℝ, ∃ u : T.ker,
      (∀ v : T.ker, B u v = f v) ∧ ‖u‖ ≤ (C : ℝ) ^ 2 * ‖f‖ ∧
        ∀ w : T.ker, (∀ v : T.ker, B w v = f v) → w = u := by
  intro f
  let : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  let J := A.comp T.ker.subtypeL
  obtain ⟨u, hu, hbound, huniq⟩ :=
    existsUnique_hilbertFactored_weakSolution J C (fun v => hA v v.property) f
  refine ⟨u, fun v => (hB u v).symm.trans (hu v), hbound, fun w hw => ?_⟩
  exact huniq w (fun v => (hB w v).trans (hw v))

#print axioms existsUnique_hilbertFactored_weakSolution
#print axioms existsUnique_weakSolution_of_hilbert_factors

end PLaplaceGenus
