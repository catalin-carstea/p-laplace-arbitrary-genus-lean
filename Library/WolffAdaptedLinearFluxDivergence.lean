import WolffAdaptedLinearFluxCoefficients
import WolffPhysicalLinearTestTranspose
import WolffFluxDivergenceReads

noncomputable section

open Filter Function Matrix Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal ContDiff Matrix BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private def linearDisplacement {O : Opens E} (h : ℝ) (r : ChartH O 4)
    (j : Fin 2) (x : E) : ℝ :=
  (if j = 0 then Wkp.value 4 r x else 0) + h * chartDirectionalRead 3 (chartAxis j) r x

private def linearDisplacementDerivative {O : Opens E} (h : ℝ) (r : ChartH O 4)
    (i j : Fin 2) (x : E) : ℝ :=
  (if j = 0 then chartDirectionalRead 3 (chartAxis i) r x else 0) +
    h * chartDirectionalRead 2 (chartAxis i) (sobolevDirectionalL 3 (chartAxis j) r) x

private theorem linearDisplacement_hasWeakLineDerivOn {O : Opens E} (h : ℝ) (r : ChartH O 4)
    (i j : Fin 2) :
    HasWeakLineDerivOn (volume : Measure E) O (linearDisplacement h r j)
      (linearDisplacementDerivative h r i j) (chartAxis i) := by
  let dj := sobolevDirectionalL 3 (chartAxis j) r
  have hd := ((sobolevDirectionalL_weak 2 (chartAxis i) dj).congr_ae
    (chartDirectionalL_value_ae 3 (chartAxis j) r)).congr_ae_deriv
    (chartDirectionalL_value_ae 2 (chartAxis i) dj)
  have hval : HasWeakLineDerivOn (volume : Measure E) O
      (fun x => if j = 0 then Wkp.value 4 r x else 0)
      (fun x => if j = 0 then chartDirectionalRead 3 (chartAxis i) r x else 0) (chartAxis i) := by
    by_cases hj : j = 0
    · simpa only [hj, ite_true] using wolffH4_hasWeakLineDerivOn_chartDirectionalRead r i
    · simp only [hj, ite_false]
      change HasWeakLineDerivOn (volume : Measure E) O (0 : E → ℝ) 0 (chartAxis i)
      exact hasWeakLineDerivOn_zero
  change HasWeakLineDerivOn (volume : Measure E) O
    ((fun x => if j = 0 then Wkp.value 4 r x else 0) + h • chartDirectionalRead 3 (chartAxis j) r)
    ((fun x => if j = 0 then chartDirectionalRead 3 (chartAxis i) r x else 0) +
      h • chartDirectionalRead 2 (chartAxis i) dj) (chartAxis i)
  exact hval.add (hd.const_smul h)

/-- The positive physical weak divergence of the exact linearized flux,
written using the weak second chart derivatives of the correction. -/
def wolffAdaptedLinearFluxDivergenceDensity {O : Opens E} (p h : ℝ)
    (γ : E → ℝ) (C : E → Mat₂) (a : E → E) (r : ChartH O 4) (x : E) : ℝ :=
  ∑ i, ∑ j, (wolffAdaptedLinearFluxCoefficient p h γ C a i j x * linearDisplacementDerivative h r i j x +
    fderiv ℝ (wolffAdaptedLinearFluxCoefficient p h γ C a i j) x (chartAxis i) * linearDisplacement h r j x)

/-- The physical H⁴ correction supplies the tested derivative of the
actual metric linear flux by the weak product rule. -/
theorem wolffAdaptedLinearFlux_testedDivergence
    {O : Opens E} {h : ℝ} {r : ChartH O 4} (J : PhysicalClosedH4Jet O h r)
    (p : ℝ) (γ : E → ℝ) (C : E → Mat₂) (a : E → E)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (wolffAdaptedLinearFluxCoefficient p h γ C a i j) O) :
    WolffTestedFluxDivergence O (wolffAdaptedLinearFlux p h γ C a r)
      (wolffAdaptedLinearFluxDivergenceDensity p h γ C a r) := by
  let B := wolffAdaptedLinearFluxCoefficient p h γ C a
  let D (i : Fin 2) (x : E) :=
    ∑ j, (B i j x * linearDisplacementDerivative h r i j x +
      fderiv ℝ (B i j) x (chartAxis i) * linearDisplacement h r j x)
  apply wolffTestedFluxDivergence_of_axis_derivatives _ D
  intro i
  have hProd (j : Fin 2) :
      HasWeakLineDerivOn (volume : Measure E) O
        (fun x => B i j x * linearDisplacement h r j x)
        (fun x => B i j x * linearDisplacementDerivative h r i j x +
          fderiv ℝ (B i j) x (chartAxis i) * linearDisplacement h r j x) (chartAxis i) :=
    (linearDisplacement_hasWeakLineDerivOn h r i j).contDiffOn_smul (hB i j)
  have hSum : HasWeakLineDerivOn (volume : Measure E) O
      (fun x => ∑ j, B i j x * linearDisplacement h r j x) (D i) (chartAxis i) := by
    simpa only [D, Finset.sum_apply] using HasWeakLineDerivOn.sum Finset.univ (fun j _ => hProd j)
  apply hSum.congr_ae
  filter_upwards [wolffAdaptedLinearFlux_eq_sum J p γ C a] with x hx
  exact (hx i).symm

#print axioms wolffAdaptedLinearFlux_testedDivergence
end PLaplaceGenus.Wolff
