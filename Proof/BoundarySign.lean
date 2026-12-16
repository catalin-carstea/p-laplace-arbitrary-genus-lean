import MetricSupport.Flux

noncomputable section
namespace PLaplaceGenus
open Matrix

/-- For a purely normal covector the weighted normal flux has the sign of the normal component. -/
theorem weighted_flux_sign {p w a : ℝ} {G : Mat₂} {n : Covector}
    (hG : G.PosDef) (hn : n ≠ 0) (hw : 0 < w) :
    (0 < w * fluxPair p G (a • n) n ↔ 0 < a) ∧
    (w * fluxPair p G (a • n) n = 0 ↔ a = 0) ∧
    (w * fluxPair p G (a • n) n < 0 ↔ a < 0) := by
  have hq : 0 < lengthSq G n := by simpa [lengthSq] using hG.inv.dotProduct_mulVec_pos hn
  have hp : 0 < Real.sqrt G.det := Real.sqrt_pos.2 hG.det_pos
  by_cases ha : a = 0
  · subst a
    simp [fluxPair]
  · have hv : a • n ≠ 0 := smul_ne_zero ha hn
    have hq' : 0 < lengthSq G (a • n) := by
      simpa [lengthSq] using hG.inv.dotProduct_mulVec_pos hv
    have hf : w * fluxPair p G (a • n) n =
        (w * Real.sqrt G.det * lengthSq G (a • n) ^ ((p - 2) / 2) * lengthSq G n) * a := by
      simp only [fluxPair, mulVec_smul, dotProduct_smul, smul_eq_mul, lengthSq]
      ring
    rw [hf]
    have hc : 0 < w * Real.sqrt G.det * lengthSq G (a • n) ^ ((p - 2) / 2) * lengthSq G n := by
      exact mul_pos (mul_pos (mul_pos hw hp) (Real.rpow_pos_of_pos hq' _)) hq
    refine ⟨mul_pos_iff_of_pos_left hc, mul_eq_zero_iff_left hc.ne', ?_⟩
    constructor
    · intro h
      by_contra h'
      exact (not_lt_of_ge (mul_nonneg hc.le (le_of_not_gt h'))) h
    · exact mul_neg_of_pos_of_neg hc

/-- Equal currents determine the same nonzero normal sign at a zero of the tangential derivative. -/
theorem equal_weighted_flux_same_sign {p w₁ w₂ a b : ℝ} {G₁ G₂ : Mat₂} {n : Covector}
    (hG₁ : G₁.PosDef) (hG₂ : G₂.PosDef) (hn : n ≠ 0)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (ha : a ≠ 0)
    (heq : w₁ * fluxPair p G₁ (a • n) n = w₂ * fluxPair p G₂ (b • n) n) :
    0 < a * b := by
  have h₁ := weighted_flux_sign (p := p) (a := a) hG₁ hn hw₁
  have h₂ := weighted_flux_sign (p := p) (a := b) hG₂ hn hw₂
  rcases lt_or_gt_of_ne ha with ha | ha
  · have hb : b < 0 := h₂.2.2.mp (heq ▸ h₁.2.2.mpr ha)
    exact mul_pos_of_neg_of_neg ha hb
  · have hb : 0 < b := h₂.1.mp (heq ▸ h₁.1.mpr ha)
    exact mul_pos ha hb

/-- In normal-first oriented boundary coordinates, equal normal currents
and a common tangential differential give the boundary homotopy sign
condition whenever the first differential is nonzero. -/
theorem boundary_sign_of_equal_normal_flux {p w₁ w₂ : ℝ} {G₁ G₂ : Mat₂} {v₁ v₂ : Covector}
    (hG₁ : G₁.PosDef) (hG₂ : G₂.PosDef) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hnc : v₁ ≠ 0) (htan : v₁ 1 = v₂ 1)
    (hflux : w₁ * fluxPair p G₁ v₁ (Pi.single 0 1) =
      w₂ * fluxPair p G₂ v₂ (Pi.single 0 1)) :
    v₁ 1 ≠ 0 ∨ 0 < v₁ 0 * v₂ 0 := by
  by_cases h : v₁ 1 = 0
  · right
    let n : Covector := Pi.single 0 1
    have hn : n ≠ 0 := by
      intro hz
      have hh := congrFun hz 0
      simp [n] at hh
    have he (v : Covector) (hv : v 1 = 0) : v = v 0 • n := by
      ext i
      fin_cases i <;> simp [n, hv]
    have he₁ := he v₁ h
    have he₂ := he v₂ (htan.symm.trans h)
    have hf : w₁ * fluxPair p G₁ (v₁ 0 • n) n = w₂ * fluxPair p G₂ (v₂ 0 • n) n := by
      conv_lhs => rw [← he₁]
      conv_rhs => rw [← he₂]
      exact hflux
    have hv₁ : v₁ 0 ≠ 0 := fun hz => hnc (by rw [he₁, hz, zero_smul])
    exact equal_weighted_flux_same_sign hG₁ hG₂ hn hw₁ hw₂ hv₁ hf
  · exact Or.inl h

/-- Linear interpolation of the two normal components avoids zero with the common tangent fixed. -/
theorem boundary_homotopy_ne_zero {t a b d : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h : d ≠ 0 ∨ 0 < a * b) : ((1 - t) * a + t * b, d) ≠ (0, 0) := by
  intro hz
  have hx : (1 - t) * a + t * b = 0 := congrArg Prod.fst hz
  have hd : d = 0 := congrArg Prod.snd hz
  rcases h with hd' | hab
  · exact hd' hd
  · have hsign := (mul_pos_iff.mp hab)
    rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h₁ : 0 ≤ (1 - t) * a := mul_nonneg (by linarith) ha.le
      have : 0 < (1 - t) * a + t * b := by
        by_cases ht : t = 0
        · subst t; simpa using ha
        · exact add_pos_of_nonneg_of_pos h₁ (mul_pos (lt_of_le_of_ne ht₀ (Ne.symm ht)) hb)
      linarith
    · have h₁ : (1 - t) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) ha.le
      have : (1 - t) * a + t * b < 0 := by
        by_cases ht : t = 0
        · subst t; simpa using ha
        · exact add_neg_of_nonpos_of_neg h₁ (mul_neg_of_pos_of_neg (lt_of_le_of_ne ht₀ (Ne.symm ht)) hb)
      linarith

#print axioms weighted_flux_sign
#print axioms equal_weighted_flux_same_sign
#print axioms boundary_sign_of_equal_normal_flux
#print axioms boundary_homotopy_ne_zero
end PLaplaceGenus
