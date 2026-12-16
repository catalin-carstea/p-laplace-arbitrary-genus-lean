import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Smoothness of a map from smoothness of pullbacks of real functions

`contMDiff_of_comp_real`: a continuous map `Φ : M → M'` between smooth manifolds (with corners,
finite-dimensional models) such that `f ∘ Φ` is smooth for every smooth `f : M' → ℝ` is smooth.
Proof: at `x`, the extended chart of `M'` at `Φ x`, multiplied by a smooth bump function centred
at `Φ x`, is a globally smooth map `g : M' → E'`; its coordinates in a basis of `E'` are smooth
real functions, so `g ∘ Φ` is smooth, and `g ∘ Φ` agrees with the chart reading of `Φ` near `x`.

`diffeomorphOfCompReal`: two mutually inverse continuous maps along which smooth real functions
pull back to smooth functions form a smooth diffeomorphism.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

section Criterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [T2Space M'] [IsManifold I' ∞ M']

omit [T2Space M'] [IsManifold I' ∞ M'] in
/-- A vector-valued function on `M'` whose real coordinates pull back smoothly pulls back
smoothly. -/
theorem contMDiff_comp_of_comp_real {Φ : M → M'}
    (hΦ : ∀ f : M' → ℝ, ContMDiff I' 𝓘(ℝ, ℝ) ∞ f → ContMDiff I 𝓘(ℝ, ℝ) ∞ (f ∘ Φ))
    {g : M' → E'} (hg : ContMDiff I' 𝓘(ℝ, E') ∞ g) :
    ContMDiff I 𝓘(ℝ, E') ∞ (g ∘ Φ) := by
  let b := Module.finBasis ℝ E'
  let L : E' ≃L[ℝ] (Fin (Module.finrank ℝ E') → ℝ) := b.equivFunL
  have hpi : ContMDiff I 𝓘(ℝ, Fin (Module.finrank ℝ E') → ℝ) ∞ (fun z => L (g (Φ z))) := by
    refine contMDiff_pi_module_iff.2 fun i => ?_
    have hi : ContMDiff I' 𝓘(ℝ, ℝ) ∞ (fun y => L (g y) i) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ E') => ℝ) i).comp
        (L : E' →L[ℝ] (Fin (Module.finrank ℝ E') → ℝ))).contMDiff.comp hg
    exact hΦ _ hi
  have : (g ∘ Φ) = fun z => L.symm (L (g (Φ z))) := by
    funext z; simp
  rw [this]
  exact (L.symm : (Fin (Module.finrank ℝ E') → ℝ) →L[ℝ] E').contMDiff.comp hpi

/-- **Smoothness from smooth pullbacks.** A continuous map along which every smooth real
function pulls back to a smooth function is smooth. -/
theorem contMDiff_of_comp_real {Φ : M → M'} (hc : Continuous Φ)
    (hΦ : ∀ f : M' → ℝ, ContMDiff I' 𝓘(ℝ, ℝ) ∞ f → ContMDiff I 𝓘(ℝ, ℝ) ∞ (f ∘ Φ)) :
    ContMDiff I I' ∞ Φ := by
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨hc.continuousAt, ?_⟩
  let y := Φ x
  let χ : SmoothBumpFunction I' y := Classical.arbitrary _
  have hg : ContMDiff I' 𝓘(ℝ, E') ∞ (fun z => χ z • extChartAt I' y z) :=
    χ.contMDiff_smul contMDiffOn_extChartAt
  have hgΦ := (contMDiff_comp_of_comp_real hΦ hg) x
  refine hgΦ.congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ z in 𝓝 x, χ (Φ z) = 1 := hc.continuousAt.eventually χ.eventuallyEq_one
  filter_upwards [h1] with z hz
  simp [hz, y]

/-- **Diffeomorphism from smooth pullbacks.** Mutually inverse continuous maps along which
smooth real functions pull back to smooth functions form a smooth diffeomorphism. -/
def diffeomorphOfCompReal [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    (Φ : M → M') (Ψ : M' → M) (hΦc : Continuous Φ) (hΨc : Continuous Ψ)
    (hΨΦ : ∀ x, Ψ (Φ x) = x) (hΦΨ : ∀ y, Φ (Ψ y) = y)
    (hΦ : ∀ f : M' → ℝ, ContMDiff I' 𝓘(ℝ, ℝ) ∞ f → ContMDiff I 𝓘(ℝ, ℝ) ∞ (f ∘ Φ))
    (hΨ : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → ContMDiff I' 𝓘(ℝ, ℝ) ∞ (f ∘ Ψ)) :
    M ≃ₘ^∞⟮I, I'⟯ M' where
  toFun := Φ
  invFun := Ψ
  left_inv := hΨΦ
  right_inv := hΦΨ
  contMDiff_toFun := contMDiff_of_comp_real hΦc hΦ
  contMDiff_invFun := contMDiff_of_comp_real hΨc hΨ

@[simp] theorem coe_diffeomorphOfCompReal [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    (Φ : M → M') (Ψ : M' → M) (hΦc : Continuous Φ) (hΨc : Continuous Ψ)
    (hΨΦ : ∀ x, Ψ (Φ x) = x) (hΦΨ : ∀ y, Φ (Ψ y) = y)
    (hΦ : ∀ f : M' → ℝ, ContMDiff I' 𝓘(ℝ, ℝ) ∞ f → ContMDiff I 𝓘(ℝ, ℝ) ∞ (f ∘ Φ))
    (hΨ : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → ContMDiff I' 𝓘(ℝ, ℝ) ∞ (f ∘ Ψ)) :
    ⇑(diffeomorphOfCompReal Φ Ψ hΦc hΨc hΨΦ hΦΨ hΦ hΨ) = Φ := rfl

end Criterion

end PLaplaceGenus

#print axioms PLaplaceGenus.contMDiff_comp_of_comp_real
#print axioms PLaplaceGenus.contMDiff_of_comp_real
#print axioms PLaplaceGenus.diffeomorphOfCompReal
