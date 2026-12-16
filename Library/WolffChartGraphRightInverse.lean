import WolffChartGraphH4Norm

noncomputable section

set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 218000

open Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem exists_chartGraph_lift_of_local_semiclassical_estimates
    (Ω Ω' : ι → Opens E) (m k : ℕ)
    (J : ∀ i, V →L[ℝ] ChartValue (Ω i))
    (J' : ∀ i, V →L[ℝ] ChartValue (Ω' i))
    (R₀ : V →L[ℝ] V) {h A C : ℝ}
    (hh : 0 < h) (h₁ : h ≤ 1) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hR₀ : ‖R₀‖ ≤ A / h)
    (hLocal : ∀ (i : ι) (f : ChartSobolevGraph Ω' m J'),
      ∃ u : AffineSobolevSpace (Ω i) k,
        Wkp.value k u = J i (R₀ f.val.1) ∧ semiclassicalWkpNormSq h k u ≤
          C * (‖R₀ f.val.1‖ ^ 2 + semiclassicalWkpNormSq h m (f.val.2 i))) :
    ∃ R : ChartSobolevGraph Ω' m J' →L[ℝ] ChartSobolevGraph Ω k J,
      (∀ f, (R f).val.1 = R₀ f.val.1) ∧
      ∀ f i, semiclassicalWkpNormSq h k ((R f).val.2 i) ≤
        C * (‖R₀ f.val.1‖ ^ 2 + semiclassicalWkpNormSq h m (f.val.2 i)) := by
  let T : ChartSobolevGraph Ω' m J' →L[ℝ] V :=
    R₀.comp ((ContinuousLinearMap.fst ℝ V _).comp (ChartSobolevGraph Ω' m J').subtypeL)
  have hTf (f : ChartSobolevGraph Ω' m J') : T f = R₀ f.val.1 := rfl
  let s (i : ι) (f : ChartSobolevGraph Ω' m J') :=
    C * (‖R₀ f.val.1‖ ^ 2 + semiclassicalWkpNormSq h m (f.val.2 i))
  let D := C * ((A / h) ^ 2 + 1)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hAdiv : 0 ≤ A / h := div_nonneg hA hh.le
  have hR (v : V) : ‖R₀ v‖ ≤ (A / h) * ‖v‖ := R₀.le_of_opNorm_le hR₀ v
  have hL (i : ι) (f : ChartSobolevGraph Ω' m J') : s i f ≤ (Real.sqrt D * ‖f‖) ^ 2 := by
    have hF₁ : ‖f.val.1‖ ≤ ‖f‖ := norm_fst_le f.val
    have hF₂ : ‖f.val.2 i‖ ≤ ‖f‖ := (norm_le_pi_norm f.val.2 i).trans (norm_snd_le f.val)
    have hE₁ : ‖R₀ f.val.1‖ ^ 2 ≤ ((A / h) * ‖f‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hAdiv (norm_nonneg f))).mpr
        ((hR f.val.1).trans (mul_le_mul_of_nonneg_left hF₁ hAdiv))
    have hE₂ : semiclassicalWkpNormSq h m (f.val.2 i) ≤ ‖f‖ ^ 2 :=
      (semiclassicalWkpNormSq_le_norm_sq hh.le h₁ m (f.val.2 i)).trans
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg f)).mpr hF₂)
    change C * (‖R₀ f.val.1‖ ^ 2 + semiclassicalWkpNormSq h m (f.val.2 i)) ≤ _
    calc
      _ ≤ C * (((A / h) * ‖f‖) ^ 2 + ‖f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hE₁ hE₂) hC
      _ = _ := by rw [mul_pow (Real.sqrt D), Real.sq_sqrt hD]; dsimp [D]; ring
  let D' := Real.sqrt D / h ^ k
  have hD' : 0 ≤ D' := div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hh.le _)
  have hL' (i : ι) (f : ChartSobolevGraph Ω' m J') :
      ∃ u : AffineSobolevSpace (Ω i) k,
        Wkp.value k u = J i (T f) ∧ ‖u‖ ≤ D' * ‖f‖ ∧ semiclassicalWkpNormSq h k u ≤ s i f := by
    obtain ⟨u, hu, hn⟩ := hLocal i f
    refine ⟨u, hu.trans (congrArg (J i) (hTf f).symm), ?_, hn⟩
    exact norm_le_of_semiclassicalWkpNormSq_le hh h₁ (Real.sqrt_nonneg D) (norm_nonneg f)
      k u (hn.trans (hL i f))
  obtain ⟨R, hR⟩ := exists_chartSobolevGraph_lift_of_estimates
    (F := ChartSobolevGraph Ω' m J') Ω k J T h s hD' hL'
  exact ⟨R, fun f => (hR f).1.trans (hTf f), fun f i => (hR f).2.1 i⟩

/-- Preserve the original L² right inverse and attach all its compatible
H⁴ readings as one bounded real-linear map. The checked quantitative graph
bound has the required factor h⁻¹ in the norm. -/
theorem exists_chartGraph_H4_rightInverse
    (Ω Ω' : ι → Opens E)
    (J : ∀ i, V →L[ℝ] ChartValue (Ω i))
    (J' : ∀ i, V →L[ℝ] ChartValue (Ω' i))
    (R₀ : V →L[ℝ] V) {h A C : ℝ}
    (hh : 0 < h) (h₁ : h ≤ 1) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hR₀ : ‖R₀‖ ≤ A / h)
    (hLocal : ∀ (i : ι) (f : ChartSobolevGraph Ω' 2 J'),
      ∃ u : AffineSobolevSpace (Ω i) 4,
        Wkp.value 4 u = J i (R₀ f.val.1) ∧ semiclassicalWkpNormSq h 4 u ≤
          C * (‖R₀ f.val.1‖ ^ 2 + semiclassicalWkpNormSq h 2 (f.val.2 i))) :
    ∃ R : ChartSobolevGraph Ω' 2 J' →L[ℝ] ChartSobolevGraph Ω 4 J,
      ∀ f, (R f).val.1 = R₀ f.val.1 ∧
        Real.sqrt (chartSobolevGraphNormSq h (R f)) ≤
          (Real.sqrt ((1 + C * (Fintype.card ι : ℝ)) * A ^ 2 + C) / h) *
            Real.sqrt (chartSobolevGraphNormSq h f) := by
  have hLift :
      ∃ R : ChartSobolevGraph Ω' 2 J' →L[ℝ] ChartSobolevGraph Ω 4 J,
        (∀ f, (R f).val.1 = R₀ f.val.1) ∧
        ∀ f i, semiclassicalWkpNormSq h 4 ((R f).val.2 i) ≤
          C * (‖R₀ f.val.1‖ ^ 2 + semiclassicalWkpNormSq h 2 (f.val.2 i)) :=
    exists_chartGraph_lift_of_local_semiclassical_estimates Ω Ω' 2 4 J J' R₀ hh h₁ hA hC hR₀ hLocal
  refine Exists.elim hLift (fun R hR => ?_)
  refine ⟨R, fun f => ⟨hR.1 f, ?_⟩⟩
  exact chartGraph_H4_quantitative_bound R₀ hh h₁ hA hC hR₀ R hR.1 hR.2 f

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_chartGraph_H4_rightInverse
