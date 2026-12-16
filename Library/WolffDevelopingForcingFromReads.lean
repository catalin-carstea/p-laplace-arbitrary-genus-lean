import WolffDevelopingForcingFromFunction

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Compatible smooth reads give a single forcing graph. Its bound uses
only the total physical area, the number of sheets and the jet bounds. -/
theorem scaledForcingGraph_of_compatibleReads
    {ι M : Type*} [Fintype ι] [MeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {Ω : ι → Opens E} {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}
    (A : DevelopingScalarAtlas μ Ω)
    (hJ : ∀ v i, (J i v : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (v : M → ℝ) ∘ A.read i)
    (hfinite : ∀ i, IsFiniteMeasure ((volume : Measure E).restrict (Ω i)))
    (k : ℕ) (h : ℝ) (hh : 0 < h) (f : ι → E → ℝ) (hf : ∀ i, Measurable (f i))
    (hCompat : ∀ i j, f i =ᵐ[(volume : Measure E).restrict (A.overlap i j)] f j)
    (hs : ∀ i, ContDiffOn ℝ k (f i) (Ω i))
    {D W : ℝ} (hD : 0 ≤ D) (hArea : (μ univ).toReal ^ (2⁻¹ : ℝ) ≤ W)
    (hjet : ∀ i n, n ≤ k → ∀ x ∈ Ω i, h^n * ‖iteratedFDeriv ℝ n (f i) x‖ ≤ D) :
    ∃ F : ChartSobolevGraph Ω k J,
      (∀ i, (Wkp.value k (F.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] f i) ∧
      normalizedSurfaceGraphNorm h F ≤
        Real.sqrt (W^2 + ((k+1 : ℕ) : ℝ) * (Fintype.card ι * W^2)) * (D/h) := by
  obtain ⟨g,hg,hread⟩ := exists_surfaceScalar_of_developingAtlas_measurableReadings A f hf hCompat
  have hc : (⋃ i, A.patch i) = univ := Set.eq_univ_of_univ_subset A.covers
  have hBound : ∀ᵐ x ∂μ, ‖g x‖ ≤ D := by
    rw [← Measure.restrict_univ (μ := μ), ← hc, ae_restrict_iUnion_iff]
    intro i
    rw [← (A.chartMeasure i).map_eq]
    apply (ae_map_iff (A.chartMeasure i).aemeasurable
      (measurableSet_le hg.norm measurable_const)).2
    filter_upwards [hread i, ae_restrict_mem (Ω i).isOpen.measurableSet] with x hxi hx
    change f i x = g (A.read i x) at hxi
    change ‖g (A.read i x)‖ ≤ D
    rw [← hxi]
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using hjet i 0 (by simp) x hx
  obtain ⟨F,hF,hB⟩ := scaledForcingGraph_of_developingFunction A hJ hfinite k h hh g f hg
    (fun i => (hread i).symm) hs D hD hBound hjet
  have hChart (i : ι) : (Wkp.value k (F.val.2 i) : E → ℝ)
      =ᵐ[(volume : Measure E).restrict (Ω i)] f i := by
    have hV : (J i F.val.1 : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] f i := by
      have he : (F.val.1 : M → ℝ) =ᵐ[Measure.map (A.read i)
          ((volume : Measure E).restrict (Ω i))] g := by
        rw [(A.chartMeasure i).map_eq]
        exact ae_mono Measure.restrict_le_self hF
      have he' : (F.val.1 : M → ℝ) ∘ A.read i =ᵐ[(volume : Measure E).restrict (Ω i)] g ∘ A.read i :=
        ae_of_ae_map (A.chartMeasure i).aemeasurable he
      exact (hJ _ i).trans (he'.trans (hread i).symm)
    have he := mem_chartSobolevGraph_iff.mp F.property i
    rw [he]
    exact hV
  let c (i : ι) := lpNorm (1 : E → ℝ) 2 ((volume : Measure E).restrict (Ω i))
  have hci (i : ι) : c i ≤ W := by
    have hmeasure : (volume : Measure E).restrict (Ω i) univ = μ (A.patch i) := by
      have he := Measure.map_apply (μ := (volume : Measure E).restrict (Ω i))
        (A.chartMeasure i).measurable MeasurableSet.univ
      simpa only [preimage_univ,(A.chartMeasure i).map_eq,Measure.restrict_apply_univ] using he.symm
    have hμle := ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ (A.patch i)))
    have hc' : c i = (μ (A.patch i)).toReal ^ (2⁻¹ : ℝ) := by
      rw [show c i = lpNorm (1 : E → ℝ) 2 ((volume : Measure E).restrict (Ω i)) from rfl,
        lpNorm_one' (by norm_num) (by norm_num)]
      change ((volume : Measure E).restrict (Ω i) univ).toReal ^ (2⁻¹ : ℝ) = _
      rw [hmeasure]
    rw [hc']
    exact (Real.rpow_le_rpow ENNReal.toReal_nonneg hμle (by positivity)).trans hArea
  have hsum : ∑ i, (c i)^2 ≤ Fintype.card ι * W^2 := by
    calc
      _ ≤ ∑ _ : ι, W^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ lpNorm_nonneg (hci i) 2
      _ = _ := by simp
  have hC : Real.sqrt (((μ univ).toReal ^ (2⁻¹ : ℝ))^2 + ((k+1 : ℕ) : ℝ) * ∑ i, (c i)^2) ≤
      Real.sqrt (W^2 + ((k+1 : ℕ) : ℝ) * (Fintype.card ι * W^2)) := by
    exact Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (by positivity) hArea 2)
      (mul_le_mul_of_nonneg_left hsum (by positivity)))
  exact ⟨F,hChart,hB.trans (mul_le_mul_of_nonneg_right hC (div_nonneg hD hh.le))⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.scaledForcingGraph_of_compatibleReads
