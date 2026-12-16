import WolffChartSobolevGraphNorm

noncomputable section

set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 218000

open Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem weighted_graph_bound {h C N A w S r out : ℝ}
    (hh : 0 < h) (h₁ : h ≤ 1) (hC : 0 ≤ C) (hN : 0 ≤ N) (hw : 0 ≤ w)
    (hS : 0 ≤ S) (hr : r ≤ (A / h) ^ 2 * w)
    (hout : out ≤ (1 + C * N) * r + C * S) :
    Real.sqrt out ≤ (Real.sqrt ((1 + C * N) * A ^ 2 + C) / h) * Real.sqrt (w + S) := by
  let D := (1 + C * N) * A ^ 2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hh2 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le h₁
  have hcs : h ^ 2 * C * S ≤ C * S :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hC hh2) hS
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  rw [mul_pow, div_pow, Real.sq_sqrt (add_nonneg hD hC), Real.sq_sqrt (add_nonneg hw hS)]
  calc
    out ≤ (1 + C * N) * ((A / h) ^ 2 * w) + C * S :=
      hout.trans (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity)) le_rfl)
    _ = (D * w + h ^ 2 * C * S) / h ^ 2 := by dsimp only [D]; field_simp [hh.ne']
    _ ≤ (D * w + C * S) / h ^ 2 :=
      div_le_div_of_nonneg_right (add_le_add_right hcs _) (sq_nonneg _)
    _ ≤ (D + C) / h ^ 2 * (w + S) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (by nlinarith [mul_nonneg hD hS, mul_nonneg hC hw]) (sq_nonneg _)

private theorem finite_chart_scalar_bound {r C : ℝ} (q u : ι → ℝ)
    (h : ∀ i, u i ≤ C * (r + q i)) :
    r + ∑ i, u i ≤
      (1 + C * (Fintype.card ι : ℝ)) * r + C * ∑ i, q i := by
  calc
    _ ≤ r + ∑ i, C * (r + q i) := add_le_add_right (Finset.sum_le_sum fun i _ => h i) r
    _ = _ := by
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring

/-- The finite-chart quantitative estimate once the physical inverse and
its local H⁴ chart bounds have been identified. -/
theorem chartGraph_H4_quantitative_bound
    {Ω Ω' : ι → Opens E}
    {J : ∀ i, V →L[ℝ] ChartValue (Ω i)}
    {J' : ∀ i, V →L[ℝ] ChartValue (Ω' i)}
    (R₀ : V →L[ℝ] V) {h A C : ℝ} (hh : 0 < h) (h₁ : h ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hR₀ : ‖R₀‖ ≤ A / h)
    (R : ChartSobolevGraph Ω' 2 J' →L[ℝ] ChartSobolevGraph Ω 4 J)
    (hValue : ∀ f, (R f).val.1 = R₀ f.val.1)
    (hRread : ∀ f i, semiclassicalWkpNormSq h 4 ((R f).val.2 i) ≤
      C * (‖R₀ f.val.1‖ ^ 2 + semiclassicalWkpNormSq h 2 (f.val.2 i)))
    (f : ChartSobolevGraph Ω' 2 J') :
    Real.sqrt (chartSobolevGraphNormSq h (R f)) ≤
      (Real.sqrt ((1 + C * (Fintype.card ι : ℝ)) * A ^ 2 + C) / h) *
        Real.sqrt (chartSobolevGraphNormSq h f) := by
  have hR (v : V) : ‖R₀ v‖ ≤ (A / h) * ‖v‖ := R₀.le_of_opNorm_le hR₀ v
  let N : ℝ := Fintype.card ι
  let w := ‖f.val.1‖ ^ 2
  let S := ∑ i, semiclassicalWkpNormSq h 2 (f.val.2 i)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hw : 0 ≤ w := sq_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => semiclassicalWkpNormSq_nonneg h 2 (f.val.2 i)
  have hAdiv : 0 ≤ A / h := div_nonneg hA hh.le
  have hR₂ : ‖R₀ f.val.1‖ ^ 2 ≤ (A / h) ^ 2 * w := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hAdiv (norm_nonneg _))).mpr (hR _)
  let r := ‖R₀ f.val.1‖ ^ 2
  let q := fun i => semiclassicalWkpNormSq h 2 (f.val.2 i)
  let u := fun i => semiclassicalWkpNormSq h 4 ((R f).val.2 i)
  have hv := congrArg (fun v : V => ‖v‖ ^ 2) (hValue f)
  have hSum : chartSobolevGraphNormSq h (R f) ≤ (1 + C * N) * r + C * S := by
    change ‖(R f).val.1‖ ^ 2 + ∑ i, u i ≤ _
    calc
      _ = r + ∑ i, u i := congrArg (fun t : ℝ => t + ∑ i, u i) hv
      _ ≤ _ := finite_chart_scalar_bound q u (fun i => hRread f i)
  change Real.sqrt (chartSobolevGraphNormSq h (R f)) ≤
    (Real.sqrt ((1 + C * N) * A ^ 2 + C) / h) * Real.sqrt (w + S)
  exact weighted_graph_bound hh h₁ hC hN hw hS hR₂ hSum

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.chartGraph_H4_quantitative_bound
