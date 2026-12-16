import WolffChartSobolevGraphNorm

noncomputable section

open TopologicalSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Carry the same forcing through the two chart changes around an
extension on fixed windows. The physical restriction law survives both
changes, and the three wavelength-independent bounds multiply. -/
theorem exists_movingForcingExtension
    {Ω Ω₀ U₀ U : ι → Opens E}
    {J : ∀ i, V →L[ℝ] ChartValue (Ω i)} {J₀ : ∀ i, V →L[ℝ] ChartValue (Ω₀ i)}
    {K₀ : ∀ i, W →L[ℝ] ChartValue (U₀ i)} {K : ∀ i, W →L[ℝ] ChartValue (U i)}
    (restrict : W →L[ℝ] V) (h : ℝ)
    (pre : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph Ω₀ 2 J₀)
    (ext : ChartSobolevGraph Ω₀ 2 J₀ →L[ℝ] ChartSobolevGraph U₀ 2 K₀)
    (post : ChartSobolevGraph U₀ 2 K₀ →L[ℝ] ChartSobolevGraph U 2 K)
    {A B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hpre : ∀ f, (pre f).val.1 = f.val.1 ∧
      Real.sqrt (chartSobolevGraphNormSq h (pre f)) ≤ A * Real.sqrt (chartSobolevGraphNormSq h f))
    (hext : ∀ f, restrict (ext f).val.1 = f.val.1 ∧
      Real.sqrt (chartSobolevGraphNormSq h (ext f)) ≤ B * Real.sqrt (chartSobolevGraphNormSq h f))
    (hpost : ∀ f, (post f).val.1 = f.val.1 ∧
      Real.sqrt (chartSobolevGraphNormSq h (post f)) ≤ C * Real.sqrt (chartSobolevGraphNormSq h f)) :
    ∃ ext' : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph U 2 K, ∀ f,
      restrict (ext' f).val.1 = f.val.1 ∧
      Real.sqrt (chartSobolevGraphNormSq h (ext' f)) ≤
        C * B * A * Real.sqrt (chartSobolevGraphNormSq h f) := by
  refine ⟨post.comp (ext.comp pre),fun f => ⟨?_,?_⟩⟩
  · change restrict (post (ext (pre f))).val.1 = f.val.1
    rw [(hpost (ext (pre f))).1,(hext (pre f)).1,(hpre f).1]
  · change Real.sqrt (chartSobolevGraphNormSq h (post (ext (pre f)))) ≤ _
    calc
      _ ≤ C * Real.sqrt (chartSobolevGraphNormSq h (ext (pre f))) := (hpost _).2
      _ ≤ C * (B * Real.sqrt (chartSobolevGraphNormSq h (pre f))) :=
        mul_le_mul_of_nonneg_left (hext _).2 hC
      _ ≤ C * (B * (A * Real.sqrt (chartSobolevGraphNormSq h f))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpre f).2 hB) hC
      _ = _ := by ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_movingForcingExtension
