import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Matrix
open scoped NNReal ENNReal ContDiff Gradient Distributions InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 8500000 in
/-- Read the checked divergence-form Schauder gradient as an actual
C¹ representative of the Sobolev solution on a smaller open patch. -/
theorem exists_contDiffOn_one_and_holderGradient_of_divergenceForm_holder
    {Ω V : Opens E} (hV : V ≤ Ω) {R : ℝ} (hR : 0 < R)
    (hRV : thickening R (V : Set E) ⊆ Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} {G : E → E} {kA kG : ℝ≥0}
    {lam Lam : ℝ} (hell : PDE.UniformlyEllipticOn (V : Set E) a lam Lam)
    (ha : HolderOnWith kA α (fun x => PDE.matrixBilinearForm (a x)) (thickening R (V : Set E)))
    (hG : HolderOnWith kG α G (thickening R (V : Set E)))
    (u : W1p Vol Ω 2)
    (hu : ∀ φ : 𝓓(Ω, ℝ), PDE.energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ Vol Ω 2 φ) =
      ∫ x in (Ω : Set E), ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) :
    ∃ v : E → ℝ, ContDiffOn ℝ 1 v V ∧
      (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict (V : Set E)] v ∧
      (W1p.gradient u : E → E) =ᵐ[(Vol).restrict (V : Set E)] ∇ v ∧
      ∃ K : ℝ≥0, HolderOnWith K α (∇ v) V := by
  obtain ⟨C, hC, hS⟩ := PDE.exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
    (n := 1) hα hα₁ (lam := lam) (Lam := Lam) (M := (kA : ℝ) * R ^ (α : ℝ))
  have hS' := hS (Omega := Ω) (u := u) hell ha hG le_rfl hu hR hRV
  let F := TauCeti.MeasureTheory.preciseRepresentative Vol (W1p.gradient u : E → E)
  have hFc : ContinuousOn F V := hS'.continuousOn hα
  have hF : (W1p.gradient u : E → E) =ᵐ[(Vol).restrict (V : Set E)] F := by
    apply TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative V.isOpen
    exact locallyIntegrableOn_of_locallyIntegrable_restrict
      (((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono_set Vol hV)).locallyIntegrable one_le_two)
  have hOrd : HasWeakFDerivOn Vol V (W1p.value u) (fun x => innerSL ℝ (F x)) :=
    ((W1p.hasWeakFDerivOn u).mono hV).congr_ae_deriv (hF.mono fun _ hx => congrArg (innerSL ℝ) hx)
  have hDc := (innerSL ℝ).continuous.comp_continuousOn hFc
  obtain ⟨v, hv, hvVal, hvD⟩ := hOrd.exists_contDiffOn_one_ae_eq hDc
  have hGrad (x : E) (hx : x ∈ V) : ∇ v x = F x := by
    rw [gradient, (hvD x hx).fderiv]
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply (F x)
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, HolderOnWith K α F V := ⟨_, hS'⟩
  refine ⟨v, hv, hvVal, ?_, K, ?_⟩
  · filter_upwards [hF, ae_restrict_mem (μ := Vol) V.isOpen.measurableSet] with x hx hxV
    exact hx.trans (hGrad x hxV).symm
  · intro x hx y hy
    rw [hGrad x hx, hGrad y hy]
    exact hK x hx y hy

theorem exists_contDiffOn_one_of_divergenceForm_holder
    {Ω V : Opens E} (hV : V ≤ Ω) {R : ℝ} (hR : 0 < R)
    (hRV : thickening R (V : Set E) ⊆ Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} {G : E → E} {kA kG : ℝ≥0}
    {lam Lam : ℝ} (hell : PDE.UniformlyEllipticOn (V : Set E) a lam Lam)
    (ha : HolderOnWith kA α (fun x => PDE.matrixBilinearForm (a x)) (thickening R (V : Set E)))
    (hG : HolderOnWith kG α G (thickening R (V : Set E)))
    (u : W1p Vol Ω 2)
    (hu : ∀ φ : 𝓓(Ω, ℝ), PDE.energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ Vol Ω 2 φ) =
      ∫ x in (Ω : Set E), ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) :
    ∃ v : E → ℝ, ContDiffOn ℝ 1 v V ∧
      (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict (V : Set E)] v ∧
      (W1p.gradient u : E → E) =ᵐ[(Vol).restrict (V : Set E)] ∇ v := by
  obtain ⟨v, hv, hvV, hvG, _⟩ := exists_contDiffOn_one_and_holderGradient_of_divergenceForm_holder
    hV hR hRV hα hα₁ hell ha hG u hu
  exact ⟨v, hv, hvV, hvG⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_contDiffOn_one_and_holderGradient_of_divergenceForm_holder
