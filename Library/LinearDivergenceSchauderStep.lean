import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Matrix.Normed
import LinearDivergenceGradientH2
import WeakQuasilinearSchauder

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric Matrix TauCeti TauCeti.PDE Function
open scoped NNReal ENNReal ContDiff Gradient Distributions InnerProductSpace Matrix.Norms.Elementwise

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev M := E →L[ℝ] E
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
local instance linearSchauderMatrixNormedAddCommGroup : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance linearSchauderMatrixNormedSpace : NormedSpace ℝ Mat := Matrix.normedSpace
local notation "Vol" => (volume : Measure E)

/-- Matrix reading of the same planar principal endomorphism. -/
def linearDivergenceMatrix : (E →L[ℝ] E) →L[ℝ] Mat :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap

@[simp]
theorem toEuclideanCLM_linearDivergenceMatrix (A : E →L[ℝ] E) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (linearDivergenceMatrix A) = A :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).apply_symm_apply A

set_option maxHeartbeats 9500000 in
/-- With C¹ coefficients and Hölder first jets, the checked H² estimate
and differentiated Schauder equation give the next classical jet. -/
theorem contDiffOn_two_and_holder_gradientDerivative_of_linear_divergence
    {W Ω U V : Opens E} (hUΩ : U ≤ Ω) (hVU : V ≤ U)
    {x : E} {r R δ : ℝ} (hU : (U : Set E) = ball x r) (hΩ : (Ω : Set E) = ball x R)
    (hr : 0 ≤ r) (hrR : r < R) (hδ : 0 < δ) (hδVU : thickening δ (V : Set E) ⊆ U)
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W)
    (hKΩ : closedBall x R ⊆ interior K)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    {A : E → M} {lo hi : ℝ} (hell : UniformlyEllipticOn K (linearDivergenceMatrix ∘ A) lo hi)
    (hA : ContDiffOn ℝ 1 A W) {G : E → E} (hG : ContDiffOn ℝ 1 G W)
    {kA kG : ℝ≥0} (hDA : HolderOnWith kA α (fderiv ℝ A) K)
    (hDG : HolderOnWith kG α (fderiv ℝ G) K)
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u W) {ku : ℝ≥0}
    (ha : HolderOnWith ku α (∇ u) K)
    (hTest : ∀ φ : 𝓓(Ω, ℝ), ∫ y in (Ω : Set E), fderiv ℝ (φ : E → ℝ) y
      (A y (∇ u y) - G y) = 0) :
    ContDiffOn ℝ 2 u V ∧ ∃ K' : ℝ≥0, HolderOnWith K' α (fderiv ℝ (∇ u)) V := by
  obtain ⟨D, hD, hD₂⟩ := exists_hasWeakFDerivOn_gradient_of_weak_linear_divergence_contDiffOn_one
    hUΩ hU hΩ hr hrR hK hKW hKΩ hell (linearDivergenceMatrix.contDiff.comp_contDiffOn hA) hG hu
    (fun φ => by simpa only [Function.comp_apply, toEuclideanCLM_linearDivergenceMatrix] using hTest φ)
  have hΩK : (Ω : Set E) ⊆ K := (show (Ω : Set E) ⊆ closedBall x R from hΩ ▸ ball_subset_closedBall).trans
    (hKΩ.trans interior_subset)
  let B := fun y => (A y,G y)
  let P := fun z : (M × E) × E => z.1.1 z.2 - z.1.2
  have hBs : ContDiffOn ℝ 1 B W := hA.prodMk hG
  have hPs : ContDiff ℝ 2 P := by
    exact (contDiff_fst.fst.clm_apply contDiff_snd).sub contDiff_fst.snd
  let prodD := ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E) (F := M) (G := E) ℝ
  have hDAp := holderOnWith_prodMk_of_sameExponent hDA hDG
  have hDB : HolderOnWith (kA + kG) α (fderiv ℝ B) K := by
    refine holderOnWith_congr_eqOn (prodD.isometry.comp_holderOnWith hDAp) fun y hy => ?_
    exact ((hA.differentiableOn one_ne_zero).differentiableAt (W.isOpen.mem_nhds (hKW hy))).fderiv_prodMk
      ((hG.differentiableOn one_ne_zero).differentiableAt (W.isOpen.mem_nhds (hKW hy)))
  have hC : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, ∀ w : E,
      c * ‖w‖ ^ 2 ≤ ⟪w, fderiv ℝ (fun v => P (B y,v)) (∇ u y) w⟫_ℝ := by
    refine ⟨lo, hell.pos, fun y hy w => ?_⟩
    have hd : fderiv ℝ (fun v => P (B y,v)) (∇ u y) = A y :=
      ((A y).hasFDerivAt.sub_const (G y)).fderiv
    rw [hd]
    rw [← toEuclideanCLM_linearDivergenceMatrix (A y)]
    rw [Matrix.inner_toEuclideanCLM, ← matrixBilinearForm_apply, matrixBilinearForm_self]
    exact (hell.2.2 hy).1 w
  have hLaw (φ : 𝓓(U, ℝ)) : (∫ y in (U : Set E),
      fderiv ℝ (φ : E → ℝ) y (P (B y,∇ u y))) = 0 := by
    let ψ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hUΩ⟩
    let f := fun y => fderiv ℝ (φ : E → ℝ) y (P (B y,∇ u y))
    have hf (y : E) (hy : y ∉ (U : Set E)) : f y = 0 := by
      unfold f
      rw [fderiv_of_notMem_tsupport ℝ (fun hh => hy (φ.tsupport_subset hh)), zero_apply]
    have h := hTest ψ
    change (∫ y in (Ω : Set E), f y) = 0 at h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hf y (fun hh => hy (hUΩ hh)))] at h
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hf).trans h
  exact contDiffOn_two_and_holder_gradientDerivative_of_weak_quasilinear_flux hK
    (show (U : Set E) ⊆ K from Set.Subset.trans hUΩ hΩK) hKW hVU hδ hδVU hα hα₁ hBs hDB hu ha hD hD₂
    isOpen_univ hPs.contDiffOn (fun _ _ => mem_univ _) hC hLaw

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_two_and_holder_gradientDerivative_of_linear_divergence
