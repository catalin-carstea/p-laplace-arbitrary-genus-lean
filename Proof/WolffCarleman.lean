import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic.NoncommRing

open scoped InnerProductSpace

namespace PLaplaceGenus.Wolff

private def commutator {R : Type*} [Ring R] (X Y : R) : R := X * Y - Y * X

section Algebra

variable {R : Type*} [Ring R]

private theorem commutator_mul_left (A B C : R) :
    commutator (A * B) C = A * commutator B C + commutator A C * B := by
  simp only [commutator]
  noncomm_ring

private theorem commutator_mul_right (A B C : R) :
    commutator A (B * C) = commutator A B * C + B * commutator A C := by
  simp only [commutator]
  noncomm_ring

private theorem commutator_add_left (A B C : R) :
    commutator (A + B) C = commutator A C + commutator B C := by
  simp only [commutator]
  noncomm_ring

private theorem commutator_sub_left (A B C : R) :
    commutator (A - B) C = commutator A C - commutator B C := by
  simp only [commutator]
  noncomm_ring

private theorem commutator_sub_right (A B C : R) :
    commutator A (B - C) = commutator A B - commutator A C := by
  simp only [commutator]
  noncomm_ring

variable [Algebra ℝ R]

private theorem commutator_smul_left (t : ℝ) (A B : R) :
    commutator (t • A) B = t • commutator A B := by
  simp only [commutator, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private theorem commutator_smul_right (t : ℝ) (A B : R) :
    commutator A (t • B) = t • commutator A B := by
  simp only [commutator, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

/-- Algebraic commutator in the conjugated adjoint estimate.
Here (A) is multiplication by (a_L), with (X a_L=-L)
and (Y a_L=0). -/
theorem adapted_carleman_commutator (X Y A : R) (L c : ℝ)
    (hXA : X * A - A * X = -L • (1 : R))
    (hYA : Commute Y A) (hYX : Commute Y X) :
    let S := X ^ 2 + Y ^ 2 + A ^ 2 - c • (1 : R)
    let K := (2 : ℝ) • (A * X) - L • (1 : R)
    S * K - K * S = (4 * L) • A ^ 2 - (4 * L) • X ^ 2 := by
  change commutator X A = -L • (1 : R) at hXA
  have hAX : commutator A X = L • (1 : R) := by
    have he : commutator A X = -commutator X A := by simp [commutator, neg_sub]
    rw [he, hXA, neg_smul, neg_neg]
  have hX : commutator X (A * X) = -L • X := by
    rw [commutator_mul_right, hXA]
    simp [commutator, Algebra.smul_mul_assoc]
  have hY : commutator Y (A * X) = 0 := by
    rw [commutator_mul_right]
    simp [commutator, hYA.eq, hYX.eq]
  have hA : commutator A (A * X) = L • A := by
    rw [commutator_mul_right, hAX]
    simp [commutator, Algebra.mul_smul_comm]
  change commutator _ _ = _
  rw [commutator_sub_right, commutator_smul_right, commutator_smul_right,
    commutator_sub_left, commutator_add_left, commutator_add_left]
  simp only [commutator_smul_left, show ∀ Z : R, commutator (1 : R) Z = 0 by simp [commutator],
    show ∀ Z : R, commutator Z (1 : R) = 0 by simp [commutator], smul_zero, sub_zero, pow_two,
    commutator_mul_left, hX, hY, hA, mul_zero, zero_mul, add_zero, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm]
  module

end Algebra

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The mixed term is the commutator pairing for a symmetric and a
skew-symmetric operator on a common invariant test space. -/
theorem norm_add_sq_of_symm_skew (S K : Module.End ℝ V)
    (hS : ∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ)
    (hK : ∀ u v, ⟪K u, v⟫_ℝ = -⟪u, K v⟫_ℝ) (v : V) :
    ‖(S + K) v‖ ^ 2 = ‖S v‖ ^ 2 + ‖K v‖ ^ 2 + ⟪v, (S * K - K * S) v⟫_ℝ := by
  simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, inner_sub_right]
  rw [norm_add_sq_real, ← hS v (K v),
    show ⟪v, K (S v)⟫_ℝ = -⟪S v, K v⟫_ℝ by
      rw [← neg_eq_iff_eq_neg, ← hK v (S v), real_inner_comm]]
  ring

/-- The second-derivative identity for commuting skew derivatives, with no
boundary terms on the invariant test space. -/
theorem norm_laplacian_sq_of_commute (X Y : Module.End ℝ V)
    (hX : ∀ u v, ⟪X u, v⟫_ℝ = -⟪u, X v⟫_ℝ)
    (hY : ∀ u v, ⟪Y u, v⟫_ℝ = -⟪u, Y v⟫_ℝ)
    (hcomm : Commute X Y) (v : V) :
    ‖(X ^ 2 + Y ^ 2) v‖ ^ 2 =
      ‖(X ^ 2) v‖ ^ 2 + 2 * ‖(X * Y) v‖ ^ 2 + ‖(Y ^ 2) v‖ ^ 2 := by
  have hxy (z : V) : Y (X z) = X (Y z) := congrArg (fun A : Module.End ℝ V => A z) hcomm.eq.symm
  rw [pow_two X, pow_two Y]
  simp only [LinearMap.add_apply, mul_apply_eq_comp]
  rw [norm_add_sq_real]
  have hmix : ⟪X (X v), Y (Y v)⟫_ℝ = ‖X (Y v)‖ ^ 2 := by
    rw [hX, ← hxy (Y v), ← hY, hxy v, real_inner_self_eq_norm_sq]
  rw [hmix]

/-- With (X,Y) skew and (A) symmetric, the square of the conjugated
operator controls both the (X) derivative and multiplication by (a_L). -/
theorem adapted_carleman_norm_sq (X Y A : Module.End ℝ V) (L c : ℝ)
    (hXA : X * A - A * X = -L • 1)
    (hYA : Commute Y A) (hYX : Commute Y X)
    (hX : ∀ u v, ⟪X u, v⟫_ℝ = -⟪u, X v⟫_ℝ)
    (hY : ∀ u v, ⟪Y u, v⟫_ℝ = -⟪u, Y v⟫_ℝ)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (v : V) :
    let S := X ^ 2 + Y ^ 2 + A ^ 2 - c • (1 : Module.End ℝ V)
    let K := (2 : ℝ) • (A * X) - L • (1 : Module.End ℝ V)
    ‖(S + K) v‖ ^ 2 = ‖S v‖ ^ 2 + ‖K v‖ ^ 2 + 4 * L * ‖X v‖ ^ 2 + 4 * L * ‖A v‖ ^ 2 := by
  intro S K
  have hS (u w : V) : ⟪S u, w⟫_ℝ = ⟪u, S w⟫_ℝ := by
    simp only [S, pow_two, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self, inner_sub_left, inner_add_left,
      inner_sub_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hX, hY, hA, neg_neg]
  have hK (u w : V) : ⟪K u, w⟫_ℝ = -⟪u, K w⟫_ℝ := by
    have h := congrArg (fun B : Module.End ℝ V => B w) hXA
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self] at h
    have he : X (A w) = A (X w) - L • w := calc
      X (A w) = (-L) • w + A (X w) := sub_eq_iff_eq_add.mp h
      _ = _ := by rw [neg_smul, sub_eq_add_neg, add_comm]
    simp only [K, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      mul_apply_eq_comp, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hA, hX, he]
    ring
  rw [norm_add_sq_of_symm_skew S K hS hK]
  have hcomm := adapted_carleman_commutator X Y A L c hXA hYA hYX
  change S * K - K * S = _ at hcomm
  rw [hcomm]
  have hAA : ⟪v, A (A v)⟫_ℝ = ‖A v‖ ^ 2 :=
    (hA v (A v)).symm.trans (real_inner_self_eq_norm_sq (A v))
  have hXX : ⟪v, X (X v)⟫_ℝ = -‖X v‖ ^ 2 := by
    linarith [hX v (X v), real_inner_self_eq_norm_sq (X v)]
  rw [pow_two A, pow_two X]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    inner_sub_right, real_inner_smul_right, hAA, hXX]
  ring

/-- The scaled first- and second-derivative terms are bounded in terms of
the scaled Laplacian and the zeroth-order term. -/
theorem scaled_derivatives_sq_le (X Y : Module.End ℝ V) (h : ℝ)
    (hX : ∀ u v, ⟪X u, v⟫_ℝ = -⟪u, X v⟫_ℝ)
    (hY : ∀ u v, ⟪Y u, v⟫_ℝ = -⟪u, Y v⟫_ℝ)
    (hcomm : Commute X Y) (v : V) :
    let Δ := X ^ 2 + Y ^ 2
    h ^ 2 * (‖X v‖ ^ 2 + ‖Y v‖ ^ 2) +
        h ^ 4 * (‖(X ^ 2) v‖ ^ 2 + 2 * ‖(X * Y) v‖ ^ 2 + ‖(Y ^ 2) v‖ ^ 2) ≤
      ‖v‖ ^ 2 / 2 + 3 * (h ^ 2 * ‖Δ v‖) ^ 2 / 2 := by
  intro Δ
  have hΔ₁ : ‖X v‖ ^ 2 + ‖Y v‖ ^ 2 = -⟪v, Δ v⟫_ℝ := by
    dsimp only [Δ]
    rw [pow_two X, pow_two Y]
    simp only [LinearMap.add_apply, mul_apply_eq_comp, inner_add_right,
      ← real_inner_self_eq_norm_sq, hX v (X v), hY v (Y v)]
    ring
  have hΔ₂ := norm_laplacian_sq_of_commute X Y hX hY hcomm v
  change ‖Δ v‖ ^ 2 = _ at hΔ₂
  have hfirst : h ^ 2 * (‖X v‖ ^ 2 + ‖Y v‖ ^ 2) ≤ (h ^ 2 * ‖Δ v‖) * ‖v‖ := by
    rw [hΔ₁, mul_assoc, mul_comm ‖Δ v‖ ‖v‖]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  rw [← hΔ₂]
  nlinarith only [hfirst, sq_nonneg (h ^ 2 * ‖Δ v‖ - ‖v‖)]

/-- A positive lower bound for the multiplier gives the zeroth-order
Carleman estimate, retaining the exact dependence on the convexification. -/
theorem adapted_carleman_zero_estimate (X Y A : Module.End ℝ V) (L c m : ℝ)
    (hL : 0 ≤ L) (hm : 0 ≤ m)
    (hXA : X * A - A * X = -L • 1)
    (hYA : Commute Y A) (hYX : Commute Y X)
    (hX : ∀ u v, ⟪X u, v⟫_ℝ = -⟪u, X v⟫_ℝ)
    (hY : ∀ u v, ⟪Y u, v⟫_ℝ = -⟪u, Y v⟫_ℝ)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (v : V) (hfloor : m * ‖v‖ ≤ ‖A v‖) :
    let S := X ^ 2 + Y ^ 2 + A ^ 2 - c • (1 : Module.End ℝ V)
    let K := (2 : ℝ) • (A * X) - L • (1 : Module.End ℝ V)
    2 * Real.sqrt L * m * ‖v‖ ≤ ‖(S + K) v‖ := by
  intro S K
  have hn := adapted_carleman_norm_sq X Y A L c hXA hYA hYX hX hY hA v
  change ‖(S + K) v‖ ^ 2 = _ at hn
  have hsq : (2 * Real.sqrt L * m * ‖v‖) ^ 2 = 4 * L * (m * ‖v‖) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hL]
    ring
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [hsq, hn]
  have ha₂ : (m * ‖v‖) ^ 2 ≤ ‖A v‖ ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hm (norm_nonneg _)) (norm_nonneg _)).mpr hfloor
  have ha := mul_le_mul_of_nonneg_left ha₂ (show 0 ≤ 4 * L by positivity)
  nlinarith only [ha, sq_nonneg ‖S v‖, sq_nonneg ‖K v‖,
    mul_nonneg hL (sq_nonneg ‖X v‖)]

end InnerProduct

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.adapted_carleman_commutator
#print axioms PLaplaceGenus.Wolff.norm_add_sq_of_symm_skew
#print axioms PLaplaceGenus.Wolff.norm_laplacian_sq_of_commute
#print axioms PLaplaceGenus.Wolff.adapted_carleman_norm_sq
#print axioms PLaplaceGenus.Wolff.scaled_derivatives_sq_le
#print axioms PLaplaceGenus.Wolff.adapted_carleman_zero_estimate
