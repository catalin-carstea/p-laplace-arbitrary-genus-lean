import Proof.AdjointAbsorption

noncomputable section

open Set

namespace PLaplaceGenus.Wolff

/-- Choose one Carleman parameter before the wavelength and shrink the
wavelength budget to satisfy all four quantitative inverse hypotheses. -/
theorem exists_physicalAdjointInverse_scale
    {p T B ε : ℝ} (hp : 0 < p) (hT : 0 ≤ T) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ L δ : ℝ, 1 ≤ L ∧ 0 < δ ∧ δ ≤ ε ∧
      ∀ h ∈ Ioc (0 : ℝ) δ,
        h * L * T ≤ p / 4 ∧ h * L * T ≤ 1 ∧ h^2 * L ≤ 1 ∧
        (25 * B * (2 * (1 + (3 * p / 4)^2 + (p - 2)^2 / 4)) * (1 + 2 / p)) *
          (h + (Real.sqrt L)⁻¹) ≤ 1 / 4 := by
  let K := 25 * B * (2 * (1 + (3 * p / 4)^2 + (p - 2)^2 / 4)) * (1 + 2 / p)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨L,η,hL,hη,hAbs⟩ := choose_adjoint_absorption_parameters K hK
  let R := 1 + L * T + L
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hLT : 0 ≤ L * T := mul_nonneg hL₀ hT
  have hR₁ : 1 ≤ R := by dsimp [R]; linarith
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  let q := min (min ε (η / 2)) (min 1 (p / 4))
  have hq : 0 < q := lt_min (lt_min hε (by positivity)) (lt_min zero_lt_one (by positivity))
  have hqε : q ≤ ε := (min_le_left ..).trans (min_le_left ..)
  have hqη : q ≤ η / 2 := (min_le_left ..).trans (min_le_right ..)
  have hq₁ : q ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have hqp : q ≤ p / 4 := (min_le_right ..).trans (min_le_right ..)
  have hδq : q / R ≤ q := div_le_self hq.le hR₁
  refine ⟨L,q/R,hL,div_pos hq hR,hδq.trans hqε,?_⟩
  intro h hh
  have hhq := hh.2.trans hδq
  have hhR : h * R ≤ q := (le_div_iff₀ hR).mp hh.2
  have hSlow : h * L * T ≤ q := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (show L * T ≤ R by dsimp [R]; linarith) hh.1.le).trans hhR
  have hQuad : h^2 * L ≤ q := by
    calc
      h^2 * L ≤ h * L := mul_le_mul_of_nonneg_right
        (by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left (hhq.trans hq₁) hh.1.le) hL₀
      _ ≤ h * R := mul_le_mul_of_nonneg_left (by dsimp [R]; linarith) hh.1.le
      _ ≤ q := hhR
  exact ⟨hSlow.trans hqp,hSlow.trans hq₁,hQuad.trans hq₁,
    hAbs h hh.1 (lt_of_le_of_lt (hhq.trans hqη) (by linarith))⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_physicalAdjointInverse_scale
