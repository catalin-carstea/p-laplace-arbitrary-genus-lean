import TauCeti.Analysis.Sobolev.Wkp.Mollification
import TauCeti.MeasureTheory.Function.Lp.LocalApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Translation
open MeasureTheory Set Filter TauCeti TopologicalSpace
open scoped ENNReal Topology
namespace PLaplaceGenus
variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {mu : Measure E} [mu.IsAddHaarMeasure] {p : ENNReal} [Fact (1 ≤ p)]
  {Omega : Opens E}
local instance : (mu.restrict (univ : Set E)).IsAddHaarMeasure := by
  rw [Measure.restrict_univ]
  infer_instance

omit [CompleteSpace F] in
/-- A shifted smooth convolution of an Lᵖ field remains Lᵖ on the domain. -/
theorem memLp_shifted_smoothField (hp : p ≠ ⊤) (phi : ContDiffBump (0 : E))
    (f : Lp F p (mu.restrict Omega)) (h : E) :
    MemLp (fun x => Wkp.smoothField phi f (x + h)) p (mu.restrict Omega) := by
  let f0 := extendByZeroLpₗᵢ ℝ mu Omega.isOpen.measurableSet.nullMeasurableSet (subset_univ (Omega : Set E)) f
  let m := normedBumpLp hp phi (mu.restrict (univ : Set E)) f0
  have hm : (m : E → F) =ᵐ[mu.restrict (univ : Set E)] Wkp.smoothField phi f := by
    simpa only [Wkp.smoothField, Measure.restrict_univ, f0, m] using
      normedBumpLp_extendByZero_ae_eq_convolution hp phi Omega.isOpen.measurableSet.nullMeasurableSet f
  have he := (measurePreserving_add_right (mu.restrict (univ : Set E)) h).quasiMeasurePreserving.ae_eq_comp hm
  have ht := Measure.coeFn_translateLp (mu := mu.restrict (univ : Set E)) h m
  have hae : ((mu.restrict (univ : Set E)).translateLp p h m : E → F) =ᵐ[mu.restrict Omega]
      fun x => Wkp.smoothField phi f (x + h) := by
    exact (ht.trans he).filter_mono (ae_mono (Measure.restrict_mono_set mu (subset_univ (Omega : Set E))))
  exact ((Lp.memLp ((mu.restrict (univ : Set E)).translateLp p h m)).mono_measure
    (Measure.restrict_mono_set mu (subset_univ (Omega : Set E)))).ae_eq hae

/-- At a fixed shift, smooth zero-extension convolutions converge in Lᵖ to the
shifted zero extension as the bump radius shrinks. -/
theorem shifted_smoothField_tendsto (hp : p ≠ ⊤) {I : Type*} {l : Filter I}
    (phi : I → ContDiffBump (0 : E))
    (hphi : Tendsto (fun i => (phi i).rOut) l (𝓝 0))
    (f : Lp F p (mu.restrict Omega)) (h : E)
    (q : I → Lp F p (mu.restrict Omega))
    (hq : ∀ i, q i =ᵐ[mu.restrict Omega] fun x => Wkp.smoothField (phi i) f (x + h)) :
    Tendsto q l (𝓝 (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
      simpa only [one_smul] using Measure.restrict_mono_set mu (subset_univ (Omega : Set E)))
      ((mu.restrict (univ : Set E)).translateLp p h
        (extendByZeroLpₗᵢ ℝ mu Omega.isOpen.measurableSet.nullMeasurableSet (subset_univ (Omega : Set E)) f)))) := by
  let e := extendByZeroLpₗᵢ ℝ mu Omega.isOpen.measurableSet.nullMeasurableSet (subset_univ (Omega : Set E)) f
  let r : Lp F p (mu.restrict (univ : Set E)) →L[ℝ] Lp F p (mu.restrict Omega) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
      simpa only [one_smul] using Measure.restrict_mono_set mu (subset_univ (Omega : Set E)))
  let T : Lp F p (mu.restrict (univ : Set E)) ≃ₗᵢ[ℝ] Lp F p (mu.restrict (univ : Set E)) := (mu.restrict (univ : Set E)).translateLp p h
  have hm := tendsto_normedBumpLp hp hphi e
  have ht := (r.continuous.tendsto (T e)).comp ((T.continuous.tendsto e).comp hm)
  apply ht.congr'
  filter_upwards [] with i
  apply Lp.ext
  have hm' : (normedBumpLp hp (phi i) (mu.restrict (univ : Set E)) e : E → F)
      =ᵐ[mu.restrict (univ : Set E)] Wkp.smoothField (phi i) f := by
    simpa only [Wkp.smoothField, Measure.restrict_univ, e] using
      normedBumpLp_extendByZero_ae_eq_convolution hp (phi i) Omega.isOpen.measurableSet.nullMeasurableSet f
  have he := (measurePreserving_add_right (mu.restrict (univ : Set E)) h).quasiMeasurePreserving.ae_eq_comp hm'
  have htr := Measure.coeFn_translateLp (mu := mu.restrict (univ : Set E)) h
    (normedBumpLp hp (phi i) (mu.restrict (univ : Set E)) e)
  have hres : (r (T (normedBumpLp hp (phi i) (mu.restrict (univ : Set E)) e)) : E → F) =ᵐ[mu.restrict Omega]
      (T (normedBumpLp hp (phi i) (mu.restrict (univ : Set E)) e) : E → F) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _
  exact (hres.trans ((htr.trans he).filter_mono
    (ae_mono (Measure.restrict_mono_set mu (subset_univ (Omega : Set E)))))).trans (hq i).symm

#print axioms shifted_smoothField_tendsto
#print axioms memLp_shifted_smoothField
end PLaplaceGenus
