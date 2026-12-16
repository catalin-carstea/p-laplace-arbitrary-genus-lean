import BoundaryChartPairGrowthContinuity
import RegularizedFluxSecants

open InnerProductSpace
open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := ChartPlane
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

theorem abs_planar_coordinate_le_norm (z : E) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  simpa only [EuclideanSpace.inner_basisFun_real, OrthonormalBasis.norm_eq_one, mul_one]
    using abs_real_inner_le_norm z (e i)

/-- The scalar normal constitutive law inherits the monotonicity and Lipschitz
bounds of the vector law. -/
theorem planar_normal_flux_readout {F : E → E → E} {m L M : ℝ}
    (hM : 0 ≤ M)
    (hmono : ∀ x a b, m * ‖b - a‖ ^ 2 ≤ ⟪F x b - F x a, b - a⟫_ℝ)
    (hLip : ∀ x a b, ‖F x b - F x a‖ ≤ L * ‖b - a‖)
    (hSpace : ∀ x y a, ‖F y a - F x a‖ ≤ M * ‖y - x‖ * ‖a‖) :
    let Φ := fun x a t => F x (a • e 0 + t • e 1) 0
    (∀ x a b t, m * |a - b| ≤ |Φ x a t - Φ x b t|) ∧
    (∀ x a t v, |Φ x a t - Φ x a v| ≤ L * |t - v|) ∧
    (∀ x y a t, |Φ y a t - Φ x a t| ≤ M * ‖y - x‖ * (1 + |a| + |t|)) := by
  intro Φ
  refine ⟨?_, ?_, ?_⟩
  · intro x a b t
    let A : E := a • e 0 + t • e 1
    let B : E := b • e 0 + t • e 1
    have hdiff : A - B = (a - b) • e 0 := by dsimp [A, B]; rw [sub_smul]; abel
    have h := hmono x B A
    rw [hdiff, norm_smul, OrthonormalBasis.norm_eq_one, mul_one, Real.norm_eq_abs,
      inner_smul_right, EuclideanSpace.inner_basisFun_real] at h
    change m * |a - b| ^ 2 ≤ (a - b) * (Φ x a t - Φ x b t) at h
    rcases eq_or_ne a b with rfl | hab
    · simp
    have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
    apply le_of_mul_le_mul_right _ hpos
    calc
      (m * |a - b|) * |a - b| = m * |a - b| ^ 2 := by ring
      _ ≤ (a - b) * (Φ x a t - Φ x b t) := h
      _ ≤ _ := by rw [mul_comm |Φ x a t - Φ x b t|, ← abs_mul]; exact le_abs_self _
  · intro x a t v
    let T : E := a • e 0 + t • e 1
    let V : E := a • e 0 + v • e 1
    have hd : T - V = (t - v) • e 1 := by dsimp [T, V]; rw [sub_smul]; abel
    calc
      |Φ x a t - Φ x a v| ≤ ‖F x T - F x V‖ := abs_planar_coordinate_le_norm _ 0
      _ ≤ L * ‖T - V‖ := hLip x V T
      _ = _ := by rw [hd, norm_smul, OrthonormalBasis.norm_eq_one, mul_one, Real.norm_eq_abs]
  · intro x y a t
    let A : E := a • e 0 + t • e 1
    have hA : ‖A‖ ≤ |a| + |t| := by
      simpa only [norm_smul, OrthonormalBasis.norm_eq_one, Real.norm_eq_abs, mul_one]
        using norm_add_le (a • e 0) (t • e 1)
    calc
      |Φ y a t - Φ x a t| ≤ ‖F y A - F x A‖ := abs_planar_coordinate_le_norm _ 0
      _ ≤ M * ‖y - x‖ * ‖A‖ := hSpace x y A
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM (norm_nonneg _))

theorem planar_eq_normal_tangent_basis (z : E) : z 0 • e 0 + z 1 • e 1 = z := by
  classical
  simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_repr] using e.sum_repr z

end PLaplaceGenus

#print axioms PLaplaceGenus.planar_normal_flux_readout
#print axioms PLaplaceGenus.planar_eq_normal_tangent_basis
