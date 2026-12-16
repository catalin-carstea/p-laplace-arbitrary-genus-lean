import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

/-- Once a Sobolev gradient has an actual weak derivative, its
coordinate component has the corresponding Hessian column as
weak gradient. The argument uses mixed weak derivative commutation. -/
theorem hasWeakFDerivOn_gradientComponent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E}
    {u : E → ℝ} {a : E → E} {D : E → E →L[ℝ] E}
    (hu : HasWeakFDerivOn μ Ω u (fun x => innerSL ℝ (a x)))
    (ha : HasWeakFDerivOn μ Ω a D) (e : E) :
    HasWeakFDerivOn μ Ω (fun x => ⟪a x, e⟫_ℝ) (fun x => innerSL ℝ (D x e)) := by
  intro v
  let L := (innerSL ℝ).flip v
  have hv : HasWeakLineDerivOn μ Ω u (fun x => ⟪a x, v⟫_ℝ) v := hu.hasWeakLineDerivOn v
  have he : HasWeakLineDerivOn μ Ω u (fun x => ⟪a x, e⟫_ℝ) e := hu.hasWeakLineDerivOn e
  have hve : HasWeakLineDerivOn μ Ω (fun x => ⟪a x, v⟫_ℝ) (fun x => ⟪D x e, v⟫_ℝ) e :=
    (ha.hasWeakLineDerivOn e).clm_comp L
  exact hv.comm hve he

end PLaplaceGenus

#print axioms PLaplaceGenus.hasWeakFDerivOn_gradientComponent
