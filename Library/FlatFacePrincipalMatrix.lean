import FlatFaceCordes
import PlanarPositiveDetLower
import RegularizedFactoredPrincipalSymmetry
import TauPlanarCordesViscosity

open Matrix InnerProductSpace ContinuousLinearMap
open scoped Matrix.Norms.Frobenius InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := NormalPlane
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private abbrev b := normalPlaneBasis

private theorem normalPlane_matrix_quadratic (D : E →L[ℝ] E)
    (hSym : ∀ v w, ⟪D v, w⟫_ℝ = ⟪D w, v⟫_ℝ) (x y : ℝ) :
    ⟪D (x • b 0 + y • b 1), x • b 0 + y • b 1⟫_ℝ =
      normalPlaneOperatorMatrixL D 0 0 * x ^ 2 + 2 * normalPlaneOperatorMatrixL D 0 1 * x * y +
        normalPlaneOperatorMatrixL D 1 1 * y ^ 2 := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  change _ = ⟪b 0, D (b 0)⟫_ℝ * x ^ 2 + 2 * ⟪b 0, D (b 1)⟫_ℝ * x * y +
    ⟪b 1, D (b 1)⟫_ℝ * y ^ 2
  rw [show ⟪b 0, D (b 0)⟫_ℝ = ⟪D (b 0), b 0⟫_ℝ from real_inner_comm _ _,
      show ⟪b 0, D (b 1)⟫_ℝ = ⟪D (b 1), b 0⟫_ℝ from real_inner_comm _ _,
      show ⟪b 1, D (b 1)⟫_ℝ = ⟪D (b 1), b 1⟫_ℝ from real_inner_comm _ _,
      hSym (b 0) (b 1)]
  ring

private theorem normalPlane_axes_norm_sq (x y : ℝ) :
    ‖x • b 0 + y • b 1‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  have h₀ : ⟪b 0, b 0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, one_pow]
  have h₁ : ⟪b 1, b 1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, one_pow]
  have h₀₁ : ⟪b 0, b 1⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  have h₁₀ : ⟪b 1, b 0⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  rw [h₀, h₁, h₀₁, h₁₀]
  ring

theorem normalPlane_det_ge_sq_of_operator_lower (D : E →L[ℝ] E)
    (hSym : ∀ v w, ⟪D v, w⟫_ℝ = ⟪D w, v⟫_ℝ)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hD : ∀ v, ℓ * ‖v‖ ^ 2 ≤ ⟪D v, v⟫_ℝ) :
    ℓ ^ 2 ≤ (normalPlaneOperatorMatrixL D).det := by
  refine planar_det_ge_sq_of_quadratic_lower hℓ ?_ ?_
  · change ⟪b 1, D (b 0)⟫_ℝ = ⟪b 0, D (b 1)⟫_ℝ
    rw [show ⟪b 1, D (b 0)⟫_ℝ = ⟪D (b 0), b 1⟫_ℝ from real_inner_comm _ _,
      hSym (b 0) (b 1), real_inner_comm]
  · intro x y
    rw [← normalPlane_matrix_quadratic D hSym, ← normalPlane_axes_norm_sq]
    exact hD _

theorem normalPlane_principal_matrix_cordes
    {s M m : ℝ} (hs₀ : -(1 / 2 : ℝ) < s) (hs₁ : s ≤ 0)
    (hM : 0 ≤ M) (hm : 0 < m)
    {A : E → E →L[ℝ] E} (hUpper : ∀ x, ‖A x‖ ≤ M)
    (hLower : ∀ x v, m * ‖v‖ ≤ ‖A x v‖) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x a ε, 0 < ε → ∀ Δ ≥ (0 : ℝ),
      let P := normalPlaneOperatorMatrixL (regularizedFactoredPrincipal s ε (A x) a)
      let γ := planarCordesScale P
      ‖(1 : Mat) - (γ / (1 + Δ * γ)) • (P + Δ • (1 : Mat))‖ ≤ q := by
  let ℓ := (1 + 2 * s) * m ^ 2
  let B := (1 + 2 * |s|) * M ^ 2
  have hℓ : 0 < ℓ := mul_pos (by linarith) (pow_pos hm 2)
  let P (z : E × E × Set.Ioi (0 : ℝ)) :=
    normalPlaneOperatorMatrixL (regularizedFactoredPrincipal s z.2.2 (A z.1) z.2.1)
  have hSym (z : E × E × Set.Ioi (0 : ℝ)) : P z 1 0 = P z 0 1 := by
    let D := regularizedFactoredPrincipal s z.2.2 (A z.1) z.2.1
    change ⟪b 1, D (b 0)⟫_ℝ = ⟪b 0, D (b 1)⟫_ℝ
    calc
      _ = ⟪D (b 0), b 1⟫_ℝ := real_inner_comm _ _
      _ = ⟪D (b 1), b 0⟫_ℝ :=
        regularizedFactoredPrincipal_inner_comm z.2.2.property (A z.1) z.2.1 (b 0) (b 1)
      _ = _ := real_inner_comm _ _
  have hDet (z : E × E × Set.Ioi (0 : ℝ)) : ℓ ^ 2 ≤ (P z).det :=
    normalPlane_det_ge_sq_of_operator_lower _ (regularizedFactoredPrincipal_inner_comm z.2.2.property _ _)
      hℓ.le (regularizedFactoredPrincipal_lower z.2.2.property hs₀.le hs₁ hm.le _ (hLower z.1) _)
  have hD (z : E × E × Set.Ioi (0 : ℝ)) :
      ‖regularizedFactoredPrincipal s z.2.2 (A z.1) z.2.1‖ ≤ B :=
    (regularizedFactoredPrincipal_norm_le z.2.2.property _ _).trans
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hM).2 (hUpper z.1)) (by positivity))
  have hB (z : E × E × Set.Ioi (0 : ℝ)) : ‖P z‖ ^ 2 ≤ 4 * B ^ 2 := by
    have hB₀ : 0 ≤ B := by dsimp [B]; positivity
    have hentry (i j : Fin 2) : (P z i j) ^ 2 ≤ B ^ 2 := by
      let D := regularizedFactoredPrincipal s z.2.2 (A z.1) z.2.1
      have h : |⟪b i, D (b j)⟫_ℝ| ≤ B := by
        have hs := abs_real_inner_le_norm (b i) (D (b j))
        rw [OrthonormalBasis.norm_eq_one, one_mul] at hs
        have hd := D.le_opNorm (b j)
        rw [OrthonormalBasis.norm_eq_one, mul_one] at hd
        exact hs.trans (hd.trans (hD z))
      change (inner ℝ (b i) (D (b j))) ^ 2 ≤ _
      rw [← sq_abs (inner ℝ (b i) (D (b j)))]
      exact (sq_le_sq₀ (abs_nonneg _) hB₀).2 h
    rw [norm_sq_frobenius_fin_two]
    linarith only [hentry 0 0, hentry 0 1, hentry 1 0, hentry 1 1]
  have hK : 2 * ℓ ^ 2 ≤ max (2 * ℓ ^ 2) (4 * B ^ 2) := le_max_left _ _
  obtain ⟨q, hq, hq₁, hContra⟩ := exists_uniform_planarCordes_contraction P (pow_pos hℓ 2) hK
    hSym hDet (fun z => (hB z).trans (le_max_right _ _))
  refine ⟨q, hq, hq₁, fun x a ε hε Δ hΔ => ?_⟩
  let z : E × E × Set.Ioi (0 : ℝ) := (x, a, ⟨ε, hε⟩)
  have hTr : 0 ≤ (P z).trace := by
    rw [Matrix.trace_fin_two]
    have hL := regularizedFactoredPrincipal_lower hε hs₀.le hs₁ hm.le (A x) (hLower x) a
    have h₀ := hL (b 0)
    have h₁ := hL (b 1)
    rw [OrthonormalBasis.norm_eq_one, one_pow, mul_one] at h₀ h₁
    change 0 ≤ ⟪b 0, regularizedFactoredPrincipal s ε (A x) a (b 0)⟫_ℝ +
      ⟪b 1, regularizedFactoredPrincipal s ε (A x) a (b 1)⟫_ℝ
    rw [show ⟪b 0, _⟫_ℝ = ⟪_, b 0⟫_ℝ from real_inner_comm _ _,
      show ⟪b 1, _⟫_ℝ = ⟪_, b 1⟫_ℝ from real_inner_comm _ _]
    exact add_nonneg (hℓ.le.trans h₀) (hℓ.le.trans h₁)
  have hγ : 0 ≤ planarCordesScale (P z) := div_nonneg hTr (sq_nonneg _)
  exact planarCordes_add_scalar_viscosity (P z) hγ hΔ hq (hContra z)

end PLaplaceGenus

#print axioms PLaplaceGenus.normalPlane_principal_matrix_cordes
