import WolffMollifiedFluxError
import WolffClassicalMixedEquation

noncomputable section

open ContinuousLinearMap MeasureTheory MeasureTheory.Measure Matrix Set TopologicalSpace
open scoped ContDiff Convolution Distributions Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.basisFun ι ℝ

/-- Assemble the coordinate functions of a Euclidean vector field. -/
def fluxOfComponents (F : ι → E → ℝ) (x : E) : E :=
  ∑ i, F i x • e i

@[simp] theorem fluxOfComponents_apply (F : ι → E → ℝ) (x : E) (i : ι) :
    fluxOfComponents F x i = F i x := by
  simp [fluxOfComponents, EuclideanSpace.basisFun_apply, Pi.single_apply, mul_ite]

omit [DecidableEq ι] in
theorem contDiff_fluxOfComponents {n : ℕ∞} {F : ι → E → ℝ}
    (hF : ∀ i, ContDiff ℝ n (F i)) : ContDiff ℝ n (fluxOfComponents F) := by
  unfold fluxOfComponents
  exact ContDiff.sum (s := Finset.univ) fun i _ => (hF i).smul contDiff_const

omit [DecidableEq ι] in
theorem contDiff_scalarMollification {μ : Measure E} [IsAddHaarMeasure μ]
    {κ f : E → ℝ} {n : ℕ∞}
    (hκ : ContDiff ℝ n κ) (hc : HasCompactSupport κ) (hf : LocallyIntegrable f μ) :
    ContDiff ℝ n (scalarMollification μ κ f) := by
  change ContDiff ℝ n (f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ), μ] κ)
  exact hc.contDiff_convolution_right _ hf hκ

omit [DecidableEq ι] in
theorem scalarPartial_eq_gradient_apply {w : E → ℝ} (x : E) (j : ι) :
    scalarPartial (e j) w x = (∇ w x) j := by
  rw [scalarPartial, ← inner_gradient_left, EuclideanSpace.inner_basisFun_real]

private theorem euclideanCLM_gradient_apply {a : E → Matrix ι ι ℝ} (w : E → ℝ) (x : E) (i : ι) :
    toEuclideanCLM (n := ι) (𝕜 := ℝ) (a x) (∇ w x) i =
      ∑ j, a x i j * scalarPartial (e j) w x := by
  simp only [scalarPartial_eq_gradient_apply]
  rfl

/-- The regularized flux error and the regularized divergence datum,
with the sign for the energy equation. -/
def mollifiedMixedError (μ : Measure E) (κ : E → ℝ) (a : E → Matrix ι ι ℝ) (u : E → ℝ)
    (G : ι → E → ℝ) (i : ι) (x : E) : ℝ :=
  (∑ j, (mollifiedDistributionFlux μ κ (fun y => a y i j) u (e j) x -
    a x i j * scalarPartial (e j) (scalarMollification μ κ u) x)) -
      scalarMollification μ κ (G i) x

/-- The exact smooth flux paired with the mollified correction. Its
divergence equals the mollified scalar datum. -/
theorem mollified_mixedFlux {μ : Measure E} [IsAddHaarMeasure μ]
    {Ω V : Opens E} {κ u F : E → ℝ} {a : E → Matrix ι ι ℝ} {G : ι → E → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (ha : ∀ i j, ContDiff ℝ 1 (fun x => a x i j)) (hu : LocallyIntegrable u μ)
    (hG : ∀ i, LocallyIntegrable (G i) μ)
    (hWeak : ∀ φ : 𝓓(Ω, ℝ),
      (∑ i, ∑ j, ∫ y, u y * scalarPartial (e j)
        (fun z => a z i j * scalarPartial (e i) (φ : E → ℝ) z) y ∂μ) =
        (∫ y, F y * φ y ∂μ) - ∑ i, ∫ y, G i y * scalarPartial (e i) (φ : E → ℝ) y ∂μ)
    (hSupport : ∀ x ∈ V, tsupport (fun y => κ (x - y)) ⊆ (Ω : Set E)) :
    let w := scalarMollification μ κ u
    let Z (x : E) := toEuclideanCLM (n := ι) (𝕜 := ℝ) (a x) (∇ w x) +
      fluxOfComponents (mollifiedMixedError μ κ a u G) x
    ContDiff ℝ ∞ w ∧ ContDiff ℝ 1 Z ∧
      ∀ x ∈ V, (∑ i, scalarPartial (e i) (fun y => Z y i) x) = scalarMollification μ κ F x := by
  dsimp only
  let w := scalarMollification μ κ u
  let T (i : ι) (x : E) :=
    (∑ j, mollifiedDistributionFlux μ κ (fun y => a y i j) u (e j) x) -
      scalarMollification μ κ (G i) x
  let Z (x : E) := toEuclideanCLM (n := ι) (𝕜 := ℝ) (a x) (∇ w x) +
    fluxOfComponents (mollifiedMixedError μ κ a u G) x
  change ContDiff ℝ ∞ w ∧ ContDiff ℝ 1 Z ∧
    ∀ x ∈ V, (∑ i, scalarPartial (e i) (fun y => Z y i) x) = scalarMollification μ κ F x
  have hTZ (i : ι) (x : E) : Z x i = T i x := by
    change toEuclideanCLM (n := ι) (𝕜 := ℝ) (a x) (∇ w x) i + fluxOfComponents _ x i = _
    rw [euclideanCLM_gradient_apply, fluxOfComponents_apply]
    simp only [mollifiedMixedError, w, T, Finset.sum_sub_distrib]
    ring
  have hZ : Z = fluxOfComponents T := by
    funext x
    ext i
    rw [hTZ, fluxOfComponents_apply]
  have hκ₂ : ContDiff ℝ 2 κ := hκ.of_le (by norm_num)
  have hκ₁ : ContDiff ℝ 1 κ := hκ₂.of_le (by norm_num)
  have hFlux (i j : ι) : ContDiff ℝ 1 (mollifiedDistributionFlux μ κ (fun y => a y i j) u (e j)) := by
    refine (contDiff_scalarMollification (contDiff_scalarPartial hκ₂ _) (hκc.fderiv_apply ℝ _)
      (LocallyIntegrable.continuous_mul (ha i j).continuous hu)).sub ?_
    exact contDiff_scalarMollification hκ₁ hκc (LocallyIntegrable.continuous_mul
      (((ha i j).continuous_fderiv one_ne_zero).clm_apply continuous_const) hu)
  have hConv (i : ι) : ContDiff ℝ 1 (scalarMollification μ κ (G i)) :=
    contDiff_scalarMollification hκ₁ hκc (hG i)
  refine ⟨contDiff_scalarMollification hκ hκc hu, ?_, ?_⟩
  · rw [hZ]
    exact contDiff_fluxOfComponents fun i => (ContDiff.sum (s := Finset.univ) fun j _ => hFlux i j).sub (hConv i)
  · intro x hx
    have hMain := mollifiedDistributionFlux_eq e hκ hκc ha hu hG hWeak x (hSupport x hx)
    have hD (i : ι) : scalarPartial (e i) (fun y => Z y i) x =
        (∑ j, scalarPartial (e i) (mollifiedDistributionFlux μ κ (fun y => a y i j) u (e j)) x) -
          scalarPartial (e i) (scalarMollification μ κ (G i)) x := by
      rw [show (fun y => Z y i) = T i from funext (hTZ i)]
      unfold T scalarPartial
      rw [fderiv_fun_sub ((ContDiff.sum (s := Finset.univ) fun j _ => hFlux i j).differentiable one_ne_zero x)
        ((hConv i).differentiable one_ne_zero x), _root_.sub_apply, fderiv_fun_sum]
      · simp
      · exact fun j _ => (hFlux i j).differentiable one_ne_zero x
    simp only [hD, Finset.sum_sub_distrib]
    linarith

#print axioms mollified_mixedFlux

end PLaplaceGenus.Wolff
