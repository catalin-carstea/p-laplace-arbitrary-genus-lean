import WolffAffineWkp

noncomputable section

set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem norm_Lp_affineRead {U V : Opens E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : E) (h : ℝ) (hh : 0 < h)
    (hImage : affineDilation x₀ h '' (U : Set E) = (V : Set E))
    (r : ℝ) (hr : 0 ≤ r)
    (u : Lp F 2 ((volume : Measure E).restrict V))
    (v : Lp F 2 ((volume : Measure E).restrict U))
    (hRead : (v : E → F) =ᵐ[(volume : Measure E).restrict U]
      fun x => r • (u : E → F) (affineDilation x₀ h x)) :
    h * ‖v‖ = r * ‖u‖ := by
  let w := (u : E → F) ∘ affineDilation x₀ h
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hRead]
  change h * (eLpNorm (r • w) 2 ((volume : Measure E).restrict U)).toReal =
    r * (eLpNorm (u : E → F) 2 ((volume : Measure E).restrict V)).toReal
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg r), Real.norm_eq_abs, abs_of_nonneg hr,
    eLpNorm_two_affineDilation_vector x₀ h hh hImage (Lp.memLp u)]
  ring

/-- The squared semiclassical Hᵏ norm. Every weak derivative of order
j is multiplied by hʲ before its squared L² norm is added. -/
def semiclassicalWkpNormSq (h : ℝ) {U : Opens E} :
    (k : ℕ) → AffineSobolevSpace U k → ℝ
  | 0, u => ‖Wkp.value 0 u‖ ^ 2
  | k + 1, u => semiclassicalWkpNormSq h k (Wkp.lowerOrder k u) +
      (h ^ (k + 1) * ‖Wkp.iteratedGradient k u‖) ^ 2

theorem semiclassicalWkpNormSq_one {U : Opens E} (k : ℕ) (u : AffineSobolevSpace U k) :
    semiclassicalWkpNormSq 1 k u = ‖u‖ ^ 2 := by
  induction k with
  | zero => rw [semiclassicalWkpNormSq, Wkp.value_zero]
  | succ k ih =>
    rw [semiclassicalWkpNormSq, one_pow, one_mul, ih]
    exact (Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u).symm

/-- The exact semiclassical norm relation under affine pullback.
The factor h² is the area rescaling in dimension two. -/
theorem AffineWkpRead.semiclassicalNormSq
    {U V : Opens E} (x₀ : E) (h : ℝ) (hh : 0 < h)
    (hImage : affineDilation x₀ h '' (U : Set E) = (V : Set E))
    {k : ℕ} {u : AffineSobolevSpace V k} {v : AffineSobolevSpace U k}
    (hRead : AffineWkpRead (affineDilation x₀ h) h k u v) :
    h ^ 2 * ‖v‖ ^ 2 = semiclassicalWkpNormSq h k u := by
  rw [← semiclassicalWkpNormSq_one k v]
  induction k with
  | zero =>
    have hValue : h * ‖Wkp.value 0 v‖ = 1 * ‖Wkp.value 0 u‖ :=
      norm_Lp_affineRead x₀ h hh hImage 1 zero_le_one (Wkp.value 0 u) (Wkp.value 0 v)
        (by simpa only [one_smul] using hRead.value)
    simp only [semiclassicalWkpNormSq]
    rw [← mul_pow, hValue, one_mul]
  | succ k ih =>
    have hDeriv : h * ‖Wkp.iteratedGradient k v‖ =
        h ^ (k + 1) * ‖Wkp.iteratedGradient k u‖ :=
      norm_Lp_affineRead x₀ h hh hImage _ (pow_nonneg hh.le _)
        (Wkp.iteratedGradient k u) (Wkp.iteratedGradient k v) hRead.1
    simp only [semiclassicalWkpNormSq, one_pow, one_mul]
    rw [mul_add, ih hRead.2, ← mul_pow, hDeriv]

theorem AffineWkpRead.semiclassicalNorm
    {U V : Opens E} (x₀ : E) (h : ℝ) (hh : 0 < h)
    (hImage : affineDilation x₀ h '' (U : Set E) = (V : Set E))
    {k : ℕ} {u : AffineSobolevSpace V k} {v : AffineSobolevSpace U k}
    (hRead : AffineWkpRead (affineDilation x₀ h) h k u v) :
    Real.sqrt (semiclassicalWkpNormSq h k u) = h * ‖v‖ := by
  rw [← hRead.semiclassicalNormSq x₀ h hh hImage, ← mul_pow, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (mul_nonneg hh.le (norm_nonneg _))]

/-- Every W⁴,² field on the physical chart has an exact affine pullback
with all four weak derivative readouts and the scaled H⁴ norm identity. -/
theorem exists_affineW4p_semiclassicalNormSq
    {U V : Opens E} (x₀ : E) (h : ℝ) (hh : 0 < h)
    (hImage : affineDilation x₀ h '' (U : Set E) = (V : Set E)) (u : AffineSobolevSpace V 4) :
    ∃ v : AffineSobolevSpace U 4,
      AffineWkpRead (affineDilation x₀ h) h 4 u v ∧
      h ^ 2 * ‖v‖ ^ 2 = semiclassicalWkpNormSq h 4 u := by
  obtain ⟨v, hRead⟩ := exists_affineWkpRead x₀ h hh.ne' hImage 4 u
  exact ⟨v, hRead, hRead.semiclassicalNormSq x₀ h hh hImage⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.AffineWkpRead.semiclassicalNormSq
#print axioms PLaplaceGenus.Wolff.exists_affineW4p_semiclassicalNormSq
