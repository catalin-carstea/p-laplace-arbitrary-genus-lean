import WolffLocalFlatTransposeAlgebra
import WolffPhysicalLinearTestTranspose

noncomputable section

open Filter Function Matrix Set TopologicalSpace MeasureTheory TauCeti LineDeriv
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix BigOperators

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "∂" => adaptedChartPartial

/-- The Cartesian transpose on an actual inverse sheet. -/
def wolffSheetFlatTranspose (a : Fin 2 → Fin 2 → E → ℝ) (b : Fin 2 → E → ℝ)
    (d φ : E → ℝ) (x : E) : ℝ :=
  (∑ i, ∑ j, ∂ j (∂ i (fun y => a i j y * φ y)) x) -
    (∑ j, ∂ j (fun y => b j y * φ y) x) + d x * φ x

private theorem adaptedChartPartial_const_mul (j : Fin 2) (b : ℝ) (f : E → ℝ) (x : E) :
    ∂ j (fun y => b * f y) x = b * ∂ j f x := by
  change fderiv ℝ (b • f) x (chartAxis j) = _
  simp only [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul, adaptedChartPartial]

private theorem adaptedChartPartial_eq_of_eqOn
    {O : Opens E} {f g : E → ℝ} (h : EqOn f g O) {x : E} (hx : x ∈ O) (j : Fin 2) :
    ∂ j f x = ∂ j g x := by
  have he : f =ᶠ[𝓝 x] g := by
    filter_upwards [O.isOpen.mem_nhds hx] with y hy
    exact h hy
  exact congrArg (fun D : E →L[ℝ] ℝ => D (chartAxis j)) he.fderiv_eq

/-- The three physical coefficient identities identify the actual
developing transpose with the transpose obtained by testing the
normalized physical linear flux. The test `η` already includes the
positive normalization factor. -/
theorem wolffSheetFlatTranspose_eq_physical_linear_test
    {O : Opens E} (a : Fin 2 → Fin 2 → E → ℝ) (b : Fin 2 → E → ℝ) (d : E → ℝ)
    (h : ℝ) (B : Fin 2 → Fin 2 → E → ℝ) (φ η : E → ℝ)
    (hSmooth : ∀ i j, ContDiffOn ℝ ∞ (B i j) O) (hη : ContDiffOn ℝ ∞ η O)
    (hA : ∀ i j, EqOn (fun y => h ^ 2 * (a i j y * φ y))
      (fun y => h * (B i j y * η y)) O)
    (hB : ∀ j, EqOn (fun y => h ^ 2 * (b j y * φ y))
      (fun y => h * ((∑ i, ∂ i (B i j) y) * η y) + B j 0 y * η y) O)
    (hD : EqOn (fun y => h ^ 2 * (d y * φ y))
      (fun y => (∑ i, ∂ i (B i 0) y) * η y) O)
    {x : E} (hx : x ∈ O) :
    let τ : Fin 2 → E → ℝ := fun j y => ∑ i, B i j y * ∂ i η y
    h ^ 2 * wolffSheetFlatTranspose a b d φ x =
      -(τ 0 x) + h * ∑ j, ∂ j (τ j) x := by
  intro τ
  have hA₁ (i j : Fin 2) :
      EqOn (fun y => h ^ 2 * ∂ i (fun z => a i j z * φ z) y)
        (fun y => h * ∂ i (fun z => B i j z * η z) y) O := by
    intro y hy
    simpa only [adaptedChartPartial_const_mul] using adaptedChartPartial_eq_of_eqOn (hA i j) hy i
  have hA₂ (i j : Fin 2) :
      h ^ 2 * ∂ j (∂ i (fun z => a i j z * φ z)) x =
        h * ∂ j (∂ i (fun z => B i j z * η z)) x := by
    simpa only [adaptedChartPartial_const_mul] using adaptedChartPartial_eq_of_eqOn (hA₁ i j) hx j
  have hB₁ (j : Fin 2) :
      h ^ 2 * ∂ j (fun y => b j y * φ y) x =
        ∂ j (fun y => h * ((∑ i, ∂ i (B i j) y) * η y) + B j 0 y * η y) x := by
    simpa only [adaptedChartPartial_const_mul] using adaptedChartPartial_eq_of_eqOn (hB j) hx j
  unfold wolffSheetFlatTranspose
  simp only [mul_add, mul_sub, Finset.mul_sum, hA₂, hB₁, hD hx]
  have he := adaptedChartLinearTranspose_coefficients_on h B η hSmooth hη hx
  simpa only [Finset.mul_sum] using he

/-- The scaled chart transpose of the actual developing operator tests
the normalized physical linear divergence, if the physical flux and the
three chart coefficients have the displayed common readings. -/
theorem wolff_actual_normalized_linear_test_on
    {O : Opens E} (a : Fin 2 → Fin 2 → E → ℝ) (b : Fin 2 → E → ℝ) (d : E → ℝ)
    (h : ℝ) (B : Fin 2 → Fin 2 → E → ℝ) (hSmooth : ∀ i j, ContDiffOn ℝ ∞ (B i j) O)
    (r : E → ℝ) (dr : Fin 2 → E → ℝ)
    (hDr : ∀ j, HasWeakLineDerivOn (volume : Measure E) O r (dr j) (chartAxis j))
    (F : E → E) (D n scale : E → ℝ) (hs : ContDiffOn ℝ ∞ scale O)
    (hD : WolffTestedFluxDivergence O F D)
    (hn : n =ᵐ[(volume : Measure E).restrict O] fun x => scale x * D x)
    (hF : ∀ᵐ x ∂(volume : Measure E).restrict O, ∀ i,
      F x i = ∑ j, B i j x * ((if j = 0 then r x else 0) + h * dr j x))
    (hA : ∀ i j, EqOn (fun y => h ^ 2 * a i j y)
      (fun y => h * B i j y * scale y) O)
    (hB : ∀ j, EqOn (fun y => h ^ 2 * b j y)
      (fun y => (h * (∑ i, ∂ i (B i j) y) + B j 0 y) * scale y) O)
    (hMass : EqOn (fun y => h ^ 2 * d y)
      (fun y => (∑ i, ∂ i (B i 0) y) * scale y) O)
    (φ : 𝓓(O, ℝ)) :
    (∫ x in (O : Set E), (h ^ 2 * wolffSheetFlatTranspose a b d φ x) * r x) =
      ∫ x in (O : Set E), φ x * n x := by
  obtain ⟨η, hEta⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hs φ
  have hη (x : E) : η x = scale x * φ x := congrFun hEta x
  have hχ (i j : Fin 2) : ∃ t : 𝓓(O, ℝ), (t : E → ℝ) = fun x => B i j x * ∂ i η x := by
    obtain ⟨t, ht⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn
      (hSmooth i j) (∂_{chartAxis i} η)
    refine ⟨t, ?_⟩
    funext x
    rw [ht]
    simp only [smul_eq_mul, TestFunction.lineDerivOp_apply_eq_fderiv, adaptedChartPartial]
  choose χ hχ using hχ
  let τ (j : Fin 2) := ∑ i, χ i j
  have hτ (j : Fin 2) : (τ j : E → ℝ) = fun x => ∑ i, B i j x * ∂ i η x := by
    funext x
    simp only [τ, sum_apply, hχ]
  have hFlux : wolffFluxTestIntegrand η F =ᵐ[(volume : Measure E).restrict O]
      fun x => τ 0 x * r x + h * ∑ j, τ j x * dr j x := by
    filter_upwards [hF] with x hx
    have hder (i : Fin 2) :
        lineDeriv ℝ (η : E → ℝ) x (chartAxis i) = ∂ i η x :=
      (η.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
    simp only [wolffFluxTestIntegrand, hder, hx, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hSum (j : Fin 2) :
        (∑ i, ∂ i η x * (B i j x * ((if j = 0 then r x else 0) + h * dr j x))) =
          (if j = 0 then τ 0 x * r x else 0) + h * (τ j x * dr j x) := by
      have hterm (i : Fin 2) :
          ∂ i η x * (B i j x * ((if j = 0 then r x else 0) + h * dr j x)) =
            (B i j x * ∂ i η x) * ((if j = 0 then r x else 0) + h * dr j x) := by ring
      simp only [hterm, ← Finset.sum_mul, ← congrFun (hτ j) x]
      by_cases hj : j = 0 <;> simp [hj] <;> ring
    simp only [hSum, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  have hPhys := wolff_physical_linear_test_transpose h r dr hDr F D n scale hD hn φ η hη τ hFlux
  refine (integral_congr_ae ?_).trans hPhys
  filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with x hx
  have hEq := wolffSheetFlatTranspose_eq_physical_linear_test a b d
    h B φ η hSmooth η.contDiff.contDiffOn
    (fun i j y hy => by
      have he := hA i j hy
      dsimp only at he ⊢
      rw [← mul_assoc, he, hη]
      ring)
    (fun j y hy => by
      have he := hB j hy
      dsimp only at he ⊢
      rw [← mul_assoc, he, hη]
      ring)
    (fun y hy => by
      have he := hMass hy
      dsimp only at he ⊢
      rw [← mul_assoc, he, hη]
      ring)
    hx
  have hτd (j : Fin 2) :
      lineDeriv ℝ (τ j : E → ℝ) x (chartAxis j) = ∂ j (fun y => ∑ i, B i j y * ∂ i η y) x := by
    rw [((τ j).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    change ∂ j (τ j) x = _
    rw [hτ j]
  rw [hEq]
  simp only [hτd, congrFun (hτ 0) x]

#print axioms wolff_actual_normalized_linear_test_on
#print axioms wolffSheetFlatTranspose_eq_physical_linear_test
end PLaplaceGenus.Wolff
