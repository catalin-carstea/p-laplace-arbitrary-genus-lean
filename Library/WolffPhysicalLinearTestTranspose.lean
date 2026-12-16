import WolffUndoNormalizedTest

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal Distributions BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Test the positive physical divergence using a normalized test. If the
linear flux paired against that test has the displayed first-order
coefficient read, its transpose on the original test is
`-τ₀ + h * ∑ j, ∂ⱼτⱼ`. -/
theorem wolff_physical_linear_test_transpose
    {O : Opens E} (h : ℝ) (r : E → ℝ) (dr : Fin 2 → E → ℝ)
    (hDr : ∀ j, HasWeakLineDerivOn (volume : Measure E) O r (dr j) (chartAxis j))
    (F : E → E) (D n scale : E → ℝ) (hD : WolffTestedFluxDivergence O F D)
    (hn : n =ᵐ[(volume : Measure E).restrict O] fun x => scale x * D x)
    (φ η : 𝓓(O, ℝ)) (hη : ∀ x, η x = scale x * φ x)
    (τ : Fin 2 → 𝓓(O, ℝ))
    (hFlux : wolffFluxTestIntegrand η F =ᵐ[(volume : Measure E).restrict O]
      fun x => τ 0 x * r x + h * ∑ j, τ j x * dr j x) :
    (∫ x in (O : Set E), (-(τ 0 x) + h * ∑ j, lineDeriv ℝ (τ j : E → ℝ) x (chartAxis j)) * r x) =
      ∫ x in (O : Set E), φ x * n x := by
  let V (j : Fin 2) (x : E) := τ j x * dr j x
  let W (j : Fin 2) (x : E) := lineDeriv ℝ (τ j : E → ℝ) x (chartAxis j) * r x
  have hr : Integrable (fun x => τ 0 x * r x) ((volume : Measure E).restrict O) :=
    (TestFunction.integrable_smul (τ 0) (hDr 0).locallyIntegrableOn).restrict
  have hV (j : Fin 2) : Integrable (V j) ((volume : Measure E).restrict O) :=
    (TestFunction.integrable_smul (τ j) (hDr j).locallyIntegrableOn_deriv).restrict
  have hW (j : Fin 2) : Integrable (W j) ((volume : Measure E).restrict O) :=
    (integrable_lineDeriv_smul_of_locallyIntegrableOn (hDr j).locallyIntegrableOn (τ j) (chartAxis j)).restrict
  have hPair (j : Fin 2) : (∫ x in (O : Set E), W j x) = -∫ x in (O : Set E), V j x := by
    have htest := (hDr j).integral_lineDeriv_smul_eq_neg_integral_smul (τ j)
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (τ j) (chartAxis j),
      ← setIntegral_smul_eq_integral_smul (τ j)] at htest
    exact htest
  have hSum : (∫ x in (O : Set E), ∑ j, W j x) = -∫ x in (O : Set E), ∑ j, V j x := by
    rw [integral_finsetSum _ (fun j _ => hW j), integral_finsetSum _ (fun j _ => hV j),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => hPair j
  have hN : (∫ x in (O : Set E), η x * D x) = ∫ x in (O : Set E), φ x * n x := by
    apply integral_congr_ae
    filter_upwards [hn] with x hx
    rw [hx, hη]
    ring
  have hLeft :
      (∫ x in (O : Set E), (-(τ 0 x) + h * ∑ j, lineDeriv ℝ (τ j : E → ℝ) x (chartAxis j)) * r x) =
        -(∫ x in (O : Set E), τ 0 x * r x) + h * ∫ x in (O : Set E), ∑ j, W j x := by
    simp only [add_mul, neg_mul, mul_assoc, Finset.sum_mul]
    calc
      _ = (∫ x in (O : Set E), -(τ 0 x * r x)) + ∫ x in (O : Set E), h * ∑ j, W j x :=
        integral_add hr.neg ((integrable_finsetSum _ fun j _ => hW j).const_mul h)
      _ = _ := by rw [integral_neg, integral_const_mul]
  have hRight : (∫ x in (O : Set E), wolffFluxTestIntegrand η F x) =
      (∫ x in (O : Set E), τ 0 x * r x) + h * ∫ x in (O : Set E), ∑ j, V j x :=
    calc
      _ = ∫ x in (O : Set E), τ 0 x * r x + h * ∑ j, V j x := integral_congr_ae hFlux
      _ = (∫ x in (O : Set E), τ 0 x * r x) + ∫ x in (O : Set E), h * ∑ j, V j x :=
        integral_add hr ((integrable_finsetSum _ fun j _ => hV j).const_mul h)
      _ = _ := by rw [integral_const_mul]
  rw [hLeft, hSum, mul_neg, ← neg_add, ← hRight, hD.test η, neg_neg, hN]

/-- The directional read of the compatible H⁴ chart correction supplies
the weak derivatives used by the physical transpose. -/
theorem wolffH4_hasWeakLineDerivOn_chartDirectionalRead
    {O : Opens E} (r : ChartH O 4) (j : Fin 2) :
    HasWeakLineDerivOn (volume : Measure E) O (Wkp.value 4 r)
      (chartDirectionalRead 3 (chartAxis j) r) (chartAxis j) :=
  (sobolevDirectionalL_weak 3 (chartAxis j) r).congr_ae_deriv
    (chartDirectionalL_value_ae 3 (chartAxis j) r)

#print axioms wolff_physical_linear_test_transpose
#print axioms wolffH4_hasWeakLineDerivOn_chartDirectionalRead
end PLaplaceGenus.Wolff
