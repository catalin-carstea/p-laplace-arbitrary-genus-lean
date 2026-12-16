import WolffCorrectedPhysicalFluxRead

noncomputable section

open Filter Function Matrix Set TopologicalSpace MeasureTheory TauCeti ContinuousLinearMap
open scoped ENNReal ContDiff Topology Matrix BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private def wolffCoframeMap (C : Mat₂) : E →L[ℝ] E :=
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  L.symm.toContinuousLinearMap.comp ((Cᵀ).mulVecLin.toContinuousLinearMap.comp L.toContinuousLinearMap)

private theorem ofLp_wolffCoframeMap (C : Mat₂) (u : E) :
    WithLp.ofLp (wolffCoframeMap C u) = Cᵀ *ᵥ WithLp.ofLp u := rfl

/-- The coefficient of the physical linear flux in one adapted
displacement direction. -/
def wolffAdaptedLinearFluxCoefficient (p h : ℝ) (γ : E → ℝ)
    (C : E → Mat₂) (a : E → E) (i j : Fin 2) (x : E) : ℝ :=
  fderiv ℝ (wolffMetricFluxAt p h (γ x) (C x) x) (a x) (wolffCoframeMap (C x) (chartAxis j)) i

theorem wolffAdaptedLinearFluxCoefficient_apply (p h : ℝ) (γ : E → ℝ)
    (C : E → Mat₂) (a : E → E) (i j : Fin 2) (x : E) :
    wolffAdaptedLinearFluxCoefficient p h γ C a i j x =
      fderiv ℝ (wolffMetricFluxAt p h (γ x) (C x) x) (a x)
        (WithLp.toLp 2 ((C x)ᵀ *ᵥ WithLp.ofLp (chartAxis j))) i := rfl

/-- The physical derivative of the radial metric flux has its exact
matrix expansion against the canonical H⁴ displacement. -/
theorem wolffAdaptedLinearFlux_eq_sum
    {O : Opens E} {h : ℝ} {r : ChartH O 4} (J : PhysicalClosedH4Jet O h r)
    (p : ℝ) (γ : E → ℝ) (C : E → Mat₂) (a : E → E) :
    ∀ᵐ x ∂(volume : Measure E).restrict O, ∀ i,
      wolffAdaptedLinearFlux p h γ C a r x i =
        ∑ j, wolffAdaptedLinearFluxCoefficient p h γ C a i j x *
          ((if j = 0 then Wkp.value 4 r x else 0) + h * chartDirectionalRead 3 (chartAxis j) r x) := by
  filter_upwards [ae_restrict_mem O.isOpen.measurableSet, J.scaledDisplacement_ae,
    wolff_coframe_relativeDisplacement_ae J C] with x hx hJ hC i
  let U (j : Fin 2) := (if j = 0 then Wkp.value 4 r x else 0) + h * chartDirectionalRead 3 (chartAxis j) r x
  have hExp : J.scaledDisplacement ⟨x, subset_closure hx⟩ = ∑ j, U j • chartAxis j := by
    rw [hJ hx]
    simp [U, add_smul, Finset.sum_add_distrib, ite_smul]
  have hDisp :
      physicalRelativeDisplacement h adaptedCoordinateFrame (wolffCoframeTranspose C) r x =
        wolffCoframeMap (C x) (∑ j, U j • chartAxis j) := by
    apply WithLp.ofLp_injective
    rw [hC hx, hExp, ofLp_wolffCoframeMap]
  rw [wolffAdaptedLinearFlux, hDisp, map_sum, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

#print axioms wolffAdaptedLinearFlux_eq_sum
end PLaplaceGenus.Wolff
