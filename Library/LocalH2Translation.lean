import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Wkp.Translation

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal

namespace PLaplaceGenus
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega V : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {h : E}

/-- Translate an H² function locally when the shifted target lies in the source. -/
noncomputable def translateH2 (hVO : MapsTo (· + h) V Omega) (u : Wkp mu Omega p 2) :
    Wkp mu V p 2 := by
  let v := W1p.translate hVO (Wkp.lowerOrder 1 u)
  let hh : MemLp (fun x => Wkp.iteratedGradient 1 u (x + h)) p (mu.restrict V) :=
    MemLp.comp_add_right_restrict_of_mapsTo (Lp.memLp (Wkp.iteratedGradient 1 u)) hVO
  let H := hh.toLp (fun x => Wkp.iteratedGradient 1 u (x + h))
  have hw := (Wkp.hasWeakFDerivOn_iteratedGradient 0 u).comp_add_right hVO
  have hv : Wkp.iteratedGradient 0 v =ᵐ[mu.restrict V]
      fun x => Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (x + h) := by
    exact W1p.gradient_translate_ae hVO (Wkp.lowerOrder 1 u)
  have hw' : HasWeakFDerivOn mu V (Wkp.iteratedGradient 0 v) H :=
    (hw.congr_ae hv.symm).congr_ae_deriv hh.coeFn_toLp.symm
  exact Wkp.mk 0 v H hw'

theorem translateH2_value_ae (hVO : MapsTo (· + h) V Omega) (u : Wkp mu Omega p 2) :
    Wkp.value 2 (translateH2 hVO u) =ᵐ[mu.restrict V] fun x => Wkp.value 2 u (x + h) := by
  exact W1p.value_translate_ae hVO (Wkp.lowerOrder 1 u)

theorem translateH2_gradient_ae (hVO : MapsTo (· + h) V Omega) (u : Wkp mu Omega p 2) :
    Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (translateH2 hVO u)) =ᵐ[mu.restrict V]
      fun x => Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (x + h) := by
  exact W1p.gradient_translate_ae hVO (Wkp.lowerOrder 1 u)

theorem translateH2_hessian_ae (hVO : MapsTo (· + h) V Omega) (u : Wkp mu Omega p 2) :
    Wkp.iteratedGradient 1 (translateH2 hVO u) =ᵐ[mu.restrict V]
      fun x => Wkp.iteratedGradient 1 u (x + h) := by
  exact MemLp.coeFn_toLp (MemLp.comp_add_right_restrict_of_mapsTo
    (Lp.memLp (Wkp.iteratedGradient 1 u)) hVO)

#print axioms translateH2
#print axioms translateH2_value_ae
#print axioms translateH2_gradient_ae
#print axioms translateH2_hessian_ae
end PLaplaceGenus
