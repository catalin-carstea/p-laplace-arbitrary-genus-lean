import Proof.WolffCoframeError
import Proof.AdjointAbsorption

open scoped InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The zeroth-order Carleman estimate survives the conjugated adjoint
perturbation. The absorption margin depends on the wavelength and the
convexification through h + 1/√L. -/
theorem coframe_carleman_absorb_perturbation
    (X Y A : Module.End ℝ V) (p h L c M C B : ℝ)
    (hp : 0 < p) (hh : 0 < h) (hL : 1 ≤ L)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hXA : X * A - A * X = -L • 1)
    (hYA : Commute Y A) (hYX : Commute Y X)
    (hX : ∀ u v, ⟪X u, v⟫_ℝ = -⟪u, X v⟫_ℝ)
    (hY : ∀ u v, ⟪Y u, v⟫_ℝ = -⟪u, Y v⟫_ℝ)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (hAm : ∀ v, h * ‖A v‖ ≤ M * ‖v‖)
    (hFloor : ∀ v, (p / (4 * h)) * ‖v‖ ≤ ‖A v‖)
    (hc : h ^ 2 * |c| ≤ C)
    (r₂ : Fin 2 → Fin 2 → Module.End ℝ V) (r₁ d : Fin 2 → Module.End ℝ V)
    (r₀ : Module.End ℝ V) (d' : Fin 2 → Fin 2 → Module.End ℝ V)
    (hr₂ : ∀ i j w, ‖r₂ i j w‖ ≤ B * h * ‖w‖)
    (hr₁ : ∀ i w, ‖r₁ i w‖ ≤ B * h * ‖w‖)
    (hr₀ : ∀ w, ‖r₀ w‖ ≤ B * h * ‖w‖)
    (hd : ∀ i w, ‖d i w‖ ≤ ‖w‖)
    (hd' : ∀ i j w, ‖d' i j w‖ ≤ ‖w‖)
    (hComm : let T : Fin 2 → Module.End ℝ V := ![h • X, h • Y]
      ∀ i j, T i * d j - d j * T i = d' i j)
    (hSmall : (25 * B * (2 * (1 + M ^ 2 + C)) * (1 + 2 / p)) *
      (h + (Real.sqrt L)⁻¹) ≤ 1 / 4) (v : V) :
    let S := X ^ 2 + Y ^ 2 + A ^ 2 - c • (1 : Module.End ℝ V)
    let K := (2 : ℝ) • (A * X) - L • (1 : Module.End ℝ V)
    let T : Fin 2 → Module.End ℝ V := ![h • X, h • Y]
    let E := (h ^ 2)⁻¹ • coframePerturbation (fun i => T i - d i) r₂ r₁ r₀
    ‖v‖ ≤ (4 / p) * h * ‖((S + K) + E) v‖ := by
  intro S K T E
  let q := ‖(S + K) v‖
  let H := coframeScaledH2Norm X Y h v
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hSqrt : 0 < Real.sqrt L := Real.sqrt_pos.2 hLpos
  have hm : 0 ≤ p / (4 * h) := by positivity
  have hZ : (2 * Real.sqrt L * (p / (4 * h))) * ‖v‖ ≤ q :=
    adapted_carleman_zero_estimate X Y A L c _ hLpos.le hm hXA hYA hYX hX hY hA v (hFloor v)
  have hZ' : ‖v‖ ≤ (2 / p) * h / Real.sqrt L * q := by
    have he : 2 * Real.sqrt L * (p / (4 * h)) = ((2 / p) * h / Real.sqrt L)⁻¹ := by
      field_simp
      ring
    rw [he, inv_mul_le_iff₀ (by positivity)] at hZ
    exact hZ
  have hH : H ≤ 2 * (1 + M ^ 2 + C) * (h ^ 2 * q + ‖v‖) :=
    adapted_carleman_scaledH2_estimate X Y A h L c M C hh hLpos.le hM hC hXA hYA hYX
      hX hY hA hAm hc v
  have hE : ‖E v‖ ≤ (25 * B) / h * H :=
    coframeConjugatedPerturbation_norm_le X Y h hh hYX.symm r₂ r₁ d r₀ d' B hB
      hr₂ hr₁ hr₀ hd hd' hComm v
  have hError := adjoint_scaled_error_bound h L (2 / p) (2 * (1 + M ^ 2 + C))
    (25 * B) ‖v‖ q H ‖E v‖ hh hLpos (by positivity) (by positivity) (by positivity)
    (norm_nonneg _) hZ' hH hE
  have hE' : ‖E v‖ ≤ q / 4 := by
    exact hError.trans (by
      have hq : 0 ≤ q := norm_nonneg _
      simpa only [div_eq_mul_inv, one_mul, mul_comm q] using mul_le_mul_of_nonneg_right hSmall hq)
  have hTri : q ≤ ‖((S + K) + E) v‖ + ‖E v‖ := by
    simpa only [q, LinearMap.add_apply, add_sub_cancel_right] using
      norm_sub_le (((S + K) + E) v) (E v)
  have hQ : q ≤ 2 * ‖((S + K) + E) v‖ := by
    linarith only [hTri, hE', norm_nonneg (((S + K) + E) v)]
  have hSqrt₁ : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hScale : (2 / p) * h / Real.sqrt L ≤ (2 / p) * h :=
    div_le_self (by positivity) hSqrt₁
  calc
    ‖v‖ ≤ (2 / p) * h * q :=
      hZ'.trans (mul_le_mul_of_nonneg_right hScale (norm_nonneg _))
    _ ≤ (2 / p) * h * (2 * ‖((S + K) + E) v‖) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = (4 / p) * h * ‖((S + K) + E) v‖ := by ring

#print axioms coframe_carleman_absorb_perturbation

end PLaplaceGenus.Wolff
