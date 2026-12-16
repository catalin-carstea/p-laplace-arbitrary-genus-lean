import WolffSurfaceScalarGraphAssembly
import WolffAffineRemainderCover

noncomputable section
set_option maxHeartbeats 1400000

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι : Type*} [MeasurableSpace M] [Fintype ι] {μ : Measure M}
variable {Ω : ι → Opens E}
variable {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}

/-- The compatible finite-atlas Sobolev graph norm with the
dimension-two semiclassical normalization. -/
def normalizedSurfaceGraphNorm (h : ℝ) {k : ℕ}
    (v : ChartSobolevGraph Ω k J) : ℝ :=
  h⁻¹ * Real.sqrt (chartSobolevGraphNormSq h v)

theorem normalizedSurfaceGraphNorm_nonneg {h : ℝ} (hh : 0 < h) {k : ℕ}
    (v : ChartSobolevGraph Ω k J) : 0 ≤ normalizedSurfaceGraphNorm h v :=
  mul_nonneg (inv_nonneg.mpr hh.le) (Real.sqrt_nonneg _)

private theorem chartNormSq_sum_le_surfaceNormSq {h : ℝ} {k : ℕ}
    (v : ChartSobolevGraph Ω k J) :
    (∑ i, normalizedChartNorm h k (v.val.2 i) ^ 2) ≤ normalizedSurfaceGraphNorm h v ^ 2 := by
  unfold normalizedChartNorm normalizedSurfaceGraphNorm
  simp only [mul_pow, Real.sq_sqrt (semiclassicalWkpNormSq_nonneg h k _), ← Finset.mul_sum]
  have hv : 0 ≤ chartSobolevGraphNormSq h v :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => semiclassicalWkpNormSq_nonneg h k _)
  rw [Real.sq_sqrt hv]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)

theorem chartNorm_le_normalizedSurfaceGraphNorm {h : ℝ} (hh : 0 < h) {k : ℕ}
    (v : ChartSobolevGraph Ω k J) (i : ι) :
    normalizedChartNorm h k (v.val.2 i) ≤ normalizedSurfaceGraphNorm h v := by
  apply (sq_le_sq₀ (normalizedChartNorm_nonneg hh k _) (normalizedSurfaceGraphNorm_nonneg hh v)).1
  exact (Finset.single_le_sum (fun j _ => sq_nonneg (normalizedChartNorm h k (v.val.2 j)))
    (Finset.mem_univ i)).trans (chartNormSq_sum_le_surfaceNormSq v)

private theorem scaledSurfaceNormSq_le_of_unscaled {h : ℝ} {k : ℕ}
    (v : ChartSobolevGraph Ω k J) (u : ChartSobolevProduct Ω k)
    (hvN : chartSobolevGraphNormSq h v ≤ 2 * ∑ i, semiclassicalWkpNormSq h k (u i)) :
    normalizedSurfaceGraphNorm h v ^ 2 ≤ 2 * ∑ i, normalizedChartNorm h k (u i) ^ 2 := by
  have hv₀ : 0 ≤ chartSobolevGraphNormSq h v :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => semiclassicalWkpNormSq_nonneg h k _)
  unfold normalizedSurfaceGraphNorm normalizedChartNorm
  simp only [mul_pow, Real.sq_sqrt hv₀, Real.sq_sqrt (semiclassicalWkpNormSq_nonneg h k _),
    ← Finset.mul_sum]
  rw [← mul_assoc 2, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left hvN (sq_nonneg _)

private theorem le_sqrt_two_mul_of_sq {x b d : ℝ}
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : x ^ 2 ≤ 2 * (b ^ 2 * d ^ 2)) :
    x ≤ Real.sqrt 2 * (b * d) := by
  apply (sq_le_sq₀ hx (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hb hd))).1
  rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_pow]

private theorem surfaceNorm_bound_from_local {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    (r s : ChartSobolevGraph Ω 4 J) (v : ChartSobolevGraph Ω 2 J)
    (u : ChartSobolevProduct Ω 2)
    (hn : ∀ i, normalizedChartNorm h 2 (u i) ≤ K *
      (normalizedChartNorm h 4 (r.val.2 i) + normalizedChartNorm h 4 (s.val.2 i)) *
      normalizedChartNorm h 4 ((r - s).val.2 i))
    (hV : normalizedSurfaceGraphNorm h v ^ 2 ≤ 2 * ∑ i, normalizedChartNorm h 2 (u i) ^ 2) :
    normalizedSurfaceGraphNorm h v ≤ (Real.sqrt 2 * K) *
      (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h s) *
      normalizedSurfaceGraphNorm h (r - s) := by
  let B := K * (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h s)
  have hB : 0 ≤ B := mul_nonneg hK
    (add_nonneg (normalizedSurfaceGraphNorm_nonneg hh r) (normalizedSurfaceGraphNorm_nonneg hh s))
  have hb (i : ι) : normalizedChartNorm h 2 (u i) ≤
      B * normalizedChartNorm h 4 ((r - s).val.2 i) :=
    (hn i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (add_le_add (chartNorm_le_normalizedSurfaceGraphNorm hh r i)
          (chartNorm_le_normalizedSurfaceGraphNorm hh s i)) hK) (normalizedChartNorm_nonneg hh 4 _))
  have hSq : (∑ i, normalizedChartNorm h 2 (u i) ^ 2) ≤
      B ^ 2 * normalizedSurfaceGraphNorm h (r - s) ^ 2 := by
    calc
      _ ≤ ∑ i, (B * normalizedChartNorm h 4 ((r - s).val.2 i)) ^ 2 :=
        Finset.sum_le_sum fun i _ => (sq_le_sq₀ (normalizedChartNorm_nonneg hh 2 _)
          (mul_nonneg hB (normalizedChartNorm_nonneg hh 4 _))).2 (hb i)
      _ ≤ _ := by
        simp only [mul_pow, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (chartNormSq_sum_le_surfaceNormSq (r - s)) (sq_nonneg _)
  have hbound := le_sqrt_two_mul_of_sq (normalizedSurfaceGraphNorm_nonneg hh v) hB
    (normalizedSurfaceGraphNorm_nonneg hh (r - s))
    (hV.trans (mul_le_mul_of_nonneg_left hSq (by norm_num)))
  simpa only [B, mul_assoc] using hbound


/-- Assemble the local normalized quadratic remainder estimates on a finite
adapted atlas. The shared scalar readout supplies the overlap agreement and
the center term of the graph. -/
theorem exists_surfaceGraph_nonlinear_remainder_bound
    (U : ι → Set M) (read : ι → E → M) (hCover : (univ : Set M) ⊆ ⋃ i, U i)
    (hMap : ∀ i, MeasurePreserving (read i) ((volume : Measure E).restrict (Ω i))
      (μ.restrict (U i)))
    (hJ : ∀ (f : Lp ℝ 2 μ) i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (f : M → ℝ) ∘ read i)
    {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    (r s : ChartSobolevGraph Ω 4 J) (g : M → ℝ) (hg : Measurable g)
    (u : ChartSobolevProduct Ω 2)
    (hu : ∀ i, (Wkp.value 2 (u i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] g ∘ read i)
    (hn : ∀ i, normalizedChartNorm h 2 (u i) ≤ K *
      (normalizedChartNorm h 4 (r.val.2 i) + normalizedChartNorm h 4 (s.val.2 i)) *
      normalizedChartNorm h 4 ((r - s).val.2 i)) :
    ∃ v : ChartSobolevGraph Ω 2 J, (v.val.1 : M → ℝ) =ᵐ[μ] g ∧
      normalizedSurfaceGraphNorm h v ≤ (Real.sqrt 2 * K) *
        (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h s) *
        normalizedSurfaceGraphNorm h (r - s) := by
  have hG := exists_surfaceScalarGraph_of_adapted_chart_representatives
    Ω U read hCover hMap J hJ h 2 g hg u hu
  let v := hG.choose
  have hv := hG.choose_spec
  have hScaled := scaledSurfaceNormSq_le_of_unscaled (h := h) v u hv.2.2
  have hBound := surfaceNorm_bound_from_local hh hK r s v u hn hScaled
  exact ⟨v, hv.1, hBound⟩

#print axioms exists_surfaceGraph_nonlinear_remainder_bound
end PLaplaceGenus.Wolff
