import WolffSmoothForcingChartNorm
import WolffSurfaceRemainderGraphBound

noncomputable section
open Set Filter MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal BigOperators
namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {ι M : Type*} [Fintype ι] [MeasurableSpace M] {μ : Measure M}
  {Ω : ι → Opens E} {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}
local notation "ν" i => (Measure.restrict (volume : Measure E) (Ω i))

theorem norm_Lp_two_le_of_ae_bound [IsFiniteMeasure μ] (v : Lp ℝ 2 μ)
    {D : ℝ} (hD : 0 ≤ D) (hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ D) :
    ‖v‖ ≤ (μ univ).toReal ^ (2⁻¹ : ℝ) * D := by
  rw [Lp.norm_def]
  have hb := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
      ENNReal.ofReal_ne_top) (eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable v) hv)
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hD,
    ENNReal.toReal_ofNat] using hb

/-- Assemble the scaled residual over its physical L² section and smooth
chart reads, with one graph constant independent of scale. -/
theorem scaledForcingGraph_of_classicalJets
    (hfinite : ∀ i, IsFiniteMeasure (ν i)) (k : ℕ) (C₀ : ℝ) :
    let c (i : ι) := lpNorm (1 : E → ℝ) 2 (ν i)
    let C₂ := C₀^2 + ((k+1 : ℕ) : ℝ) * ∑ i, (c i)^2
    ∀ (h : ℝ), 0 < h → ∀ (v : Lp ℝ 2 μ) (f : ι → E → ℝ)
        (_ : ∀ i, ContDiffOn ℝ k (f i) (Ω i))
        (_ : ∀ i, (J i v : E → ℝ) =ᵐ[ν i] f i)
        (D : ℝ), 0 ≤ D → ‖v‖ ≤ C₀ * D →
        (∀ i n, n ≤ k → ∀ x ∈ Ω i, h^n * ‖iteratedFDeriv ℝ n (f i) x‖ ≤ D) →
        ∃ F : ChartSobolevGraph Ω k J, F.val.1 = v ∧
          normalizedSurfaceGraphNorm h F ≤ Real.sqrt C₂ * (D / h) := by
  intro c C₂ h hh v f hf hread D hD hV hjet
  have hC₂ : 0 ≤ C₂ := add_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have hlocal (i : ι) := by
    let _ : IsFiniteMeasure (ν i) := hfinite i
    exact exists_scaledForcingChart_of_classicalJets h hh k (hf i) hD (hjet i)
  choose u hu huB using hlocal
  let F : ChartSobolevGraph Ω k J := ⟨(v,u),mem_chartSobolevGraph_iff.mpr
    (fun i => Lp.ext ((hu i).trans (hread i).symm))⟩
  refine ⟨F,rfl,?_⟩
  have hS : chartSobolevGraphNormSq h F ≤ C₂ * D^2 := by
    change ‖v‖^2 + ∑ i, semiclassicalWkpNormSq h k (u i) ≤ _
    have hv := pow_le_pow_left₀ (norm_nonneg v) hV 2
    calc
      _ ≤ (C₀*D)^2 + ∑ i, ((k+1 : ℕ) : ℝ) * (D*c i)^2 :=
        add_le_add hv (Finset.sum_le_sum fun i _ => huB i)
      _ = _ := by
        simp_rw [mul_pow]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        unfold C₂
        ring
  have hB := Real.sqrt_le_sqrt hS
  rw [Real.sqrt_mul hC₂, Real.sqrt_sq hD] at hB
  unfold normalizedSurfaceGraphNorm
  calc
    _ ≤ h⁻¹ * (Real.sqrt C₂ * D) := mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hh.le)
    _ = Real.sqrt C₂ * (D/h) := by ring

theorem exists_scaledForcingGraph_of_classicalJets
    (hfinite : ∀ i, IsFiniteMeasure (ν i)) (k : ℕ) (C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h : ℝ), 0 < h → ∀ (v : Lp ℝ 2 μ) (f : ι → E → ℝ)
        (_ : ∀ i, ContDiffOn ℝ k (f i) (Ω i))
        (_ : ∀ i, (J i v : E → ℝ) =ᵐ[ν i] f i)
        (D : ℝ), 0 ≤ D → ‖v‖ ≤ C₀ * D →
        (∀ i n, n ≤ k → ∀ x ∈ Ω i, h^n * ‖iteratedFDeriv ℝ n (f i) x‖ ≤ D) →
        ∃ F : ChartSobolevGraph Ω k J, F.val.1 = v ∧
          normalizedSurfaceGraphNorm h F ≤ C * (D / h) :=
  ⟨_, Real.sqrt_nonneg _, scaledForcingGraph_of_classicalJets (J := J) hfinite k C₀⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_scaledForcingGraph_of_classicalJets
