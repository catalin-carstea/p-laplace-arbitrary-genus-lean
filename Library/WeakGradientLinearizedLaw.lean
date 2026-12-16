import WeakFluxDifferentiatedLaw
import WeakGradientComponentDerivative

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Distributions Gradient InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private theorem fderiv_prod_split {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : X × E → F} {x : X} {y : E}
    (h : DifferentiableAt ℝ g (x,y)) (v : X) (w : E) :
    fderiv ℝ g (x,y) (v,w) =
      fderiv ℝ (fun a => g (a,y)) x v + fderiv ℝ (fun b => g (x,b)) y w := by
  let Tx := (ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] E)
  let Ty := (0 : E →L[ℝ] X).prod (ContinuousLinearMap.id ℝ E)
  have hx : HasFDerivAt (fun a => (a,y)) Tx x := by
    simpa only [id_eq] using
      (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const y x)
  have hy : HasFDerivAt (fun b => (x,b)) Ty y := by
    simpa only [id_eq] using
      (hasFDerivAt_const x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
  have hFx := (h.hasFDerivAt.comp x hx).fderiv
  have hFy := (h.hasFDerivAt.comp y hy).fderiv
  change fderiv ℝ (fun a => g (a,y)) x = _ at hFx
  change fderiv ℝ (fun b => g (x,b)) y = _ at hFy
  rw [hFx, hFy]
  simp only [ContinuousLinearMap.comp_apply]
  have hp : Tx v + Ty w = (v,w) := by
    ext <;> simp [Tx, Ty]
  exact (congrArg (fderiv ℝ g (x,y)) hp.symm).trans ((fderiv ℝ g (x,y)).map_add (Tx v) (Ty w))

set_option maxHeartbeats 5000000 in
/-- The coordinate derivative of a weak nonlinear solution satisfies
the exact differentiated divergence-form equation, with a source
from the differentiated coefficient. Only first-order weak jets
enter the proof. -/
theorem weak_gradientComponent_linearized_flux_law
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {u : E → ℝ} {a : E → E} {D : E → E →L[ℝ] E}
    (hu : HasWeakFDerivOn μ Ω u (fun x => innerSL ℝ (a x)))
    (ha : HasWeakFDerivOn μ Ω a D)
    {A : E → X} {DA : E → E →L[ℝ] X} {G : X × E → E}
    (hG : ∀ᵐ x ∂μ.restrict (Ω : Set E), DifferentiableAt ℝ G (A x, a x))
    (hJ : HasWeakFDerivOn μ Ω (fun x => G (A x,a x))
      (fun x => (fderiv ℝ G (A x,a x)).comp ((DA x).prod (D x))))
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x (G (A x,a x)) ∂μ = 0)
    {ι : Type*} [Fintype ι] (basis : OrthonormalBasis ι ℝ E) (e : E) :
    let M := fun x => fderiv ℝ (fun b => G (A x,b)) (a x)
    let b := fun x => fderiv ℝ (fun L => G (L,a x)) (A x) (DA x e)
    let w := fun x => ⟪a x,e⟫_ℝ
    HasWeakFDerivOn μ Ω w (fun x => innerSL ℝ (D x e)) ∧
      ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x (b x + M x (D x e)) ∂μ = 0 := by
  intro M b w
  refine ⟨hasWeakFDerivOn_gradientComponent hu ha e, ?_⟩
  intro φ
  refine (integral_congr_ae ?_).trans (integral_weakFlux_derivative_test_eq_zero basis hJ hweak e φ)
  filter_upwards [hG] with x hx
  apply congrArg (fderiv ℝ (φ : E → ℝ) x)
  exact (fderiv_prod_split hx (DA x e) (D x e)).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.weak_gradientComponent_linearized_flux_law
