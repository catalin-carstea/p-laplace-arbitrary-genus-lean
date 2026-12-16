import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Matrix.Normed
import LinearDivergenceSchauderStep
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric Matrix TauCeti TauCeti.PDE Function
open scoped NNReal ENNReal ContDiff Gradient Distributions InnerProductSpace Matrix.Norms.Elementwise

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
private abbrev M := E →L[ℝ] E
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 9500000 in
/-- Gain a third derivative from the actual differentiated divergence
equations on the same potential and common principal field. -/
theorem contDiffOn_three_of_gradient_linear_divergence
    {W Ω U V : Opens E} (hUΩ : U ≤ Ω) (hVU : V ≤ U)
    {x : E} {r R δ : ℝ} (hU : (U : Set E) = ball x r) (hΩ : (Ω : Set E) = ball x R)
    (hr : 0 ≤ r) (hrR : r < R) (hδ : 0 < δ) (hδVU : thickening δ (V : Set E) ⊆ U)
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W)
    (hKΩ : closedBall x R ⊆ interior K)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    {A : E → M} {lo hi : ℝ} (hell : UniformlyEllipticOn K (linearDivergenceMatrix ∘ A) lo hi)
    (hA : ContDiffOn ℝ 1 A W) {G : Fin 2 → E → E} (hG : ∀ i, ContDiffOn ℝ 1 (G i) W)
    {kA : ℝ≥0} {kG : Fin 2 → ℝ≥0} (hDA : HolderOnWith kA α (fderiv ℝ A) K)
    (hDG : ∀ i, HolderOnWith (kG i) α (fderiv ℝ (G i)) K)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u W) {ku : ℝ≥0}
    (hD : HolderOnWith ku α (fderiv ℝ (∇ u)) K)
    (hTest : ∀ (i : Fin 2) (φ : 𝓓(Ω, ℝ)), ∫ y in (Ω : Set E), fderiv ℝ (φ : E → ℝ) y
      (A y (fderiv ℝ (∇ u) y (e i)) - G i y) = 0) :
    ContDiffOn ℝ 3 u V := by
  let a := ∇ u
  let v := fun (i : Fin 2) y => ⟪a y, e i⟫_ℝ
  let T : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let Td := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have ha : ContDiffOn ℝ 1 a W :=
    Td.contDiff.comp_contDiffOn (hu.fderiv_of_isOpen W.isOpen (by norm_num))
  have hDir (i : Fin 2) (y : E) (hy : y ∈ W) : ∇ (v i) y = fderiv ℝ a y (e i) := by
    have hud := hu.contDiffAt (W.isOpen.mem_nhds hy)
    have hAd := (ha.differentiableOn one_ne_zero).differentiableAt (W.isOpen.mem_nhds hy)
    let proj := T.flip (e i)
    have h := (proj.hasFDerivAt.comp y hAd.hasFDerivAt).fderiv
    change fderiv ℝ (v i) y = _ at h
    have hSym := hud.isSymmSndFDerivAt (by simp)
    rw [gradient, h]
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [(InnerProductSpace.toDual ℝ E).apply_symm_apply]
    apply ContinuousLinearMap.ext
    intro t
    change ⟪fderiv ℝ a y t, e i⟫_ℝ = ⟪fderiv ℝ a y (e i), t⟫_ℝ
    have hTu : fderiv ℝ u = T ∘ a := funext fun x => (toDual_gradient (f := u) (x := x)).symm
    have hf : fderiv ℝ (fderiv ℝ u) y = T.comp (fderiv ℝ a y) := by
      rw [hTu]
      exact (T.hasFDerivAt.comp y hAd.hasFDerivAt).fderiv
    change T (fderiv ℝ a y t) (e i) = T (fderiv ℝ a y (e i)) t
    simpa only [hf, ContinuousLinearMap.comp_apply] using hSym t (e i)
  have hΩW : (Ω : Set E) ⊆ W :=
    (show (Ω : Set E) ⊆ closedBall x R from hΩ ▸ ball_subset_closedBall).trans
      (hKΩ.trans (interior_subset.trans hKW))
  have hcomp (i : Fin 2) : ContDiffOn ℝ 2 (v i) V := by
    let proj := T.flip (e i)
    have hv : ContDiffOn ℝ 1 (v i) W := proj.contDiff.comp_contDiffOn ha
    let ev := ContinuousLinearMap.apply ℝ E (e i)
    have hH : HolderOnWith (‖ev‖₊ * ku) α (∇ (v i)) K := by
      refine holderOnWith_congr_eqOn (HolderOnWith.of_dist_le fun x hx y hy => ?_)
        (fun y hy => hDir i y (hKW hy))
      have hLip := ev.lipschitzWith.dist_le_mul (fderiv ℝ a x) (fderiv ℝ a y)
      exact hLip.trans (by
        rw [NNReal.coe_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hD.dist_le hx hy) (norm_nonneg _))
    have hLaw (φ : 𝓓(Ω, ℝ)) : (∫ y in (Ω : Set E), fderiv ℝ (φ : E → ℝ) y
        (A y (∇ (v i) y) - G i y)) = 0 := by
      refine (integral_congr_ae ?_).trans (hTest i φ)
      filter_upwards [ae_restrict_mem (μ := Vol) Ω.isOpen.measurableSet] with y hy
      rw [hDir i y (hΩW hy)]
    exact (contDiffOn_two_and_holder_gradientDerivative_of_linear_divergence hUΩ hVU hU hΩ
      hr hrR hδ hδVU hK hKW hKΩ hα hα₁ hell hA (hG i) hDA (hDG i) hv hH hLaw).1
  have hVec : a = fun y => ∑ i, v i y • e i := by
    funext y
    conv_lhs => rw [← e.sum_repr (a y)]
    simp only [v, e.repr_apply_apply, real_inner_comm (e _)]
  have hAV : ContDiffOn ℝ 2 a V := by
    rw [hVec]
    exact ContDiffOn.sum (s := Finset.univ) fun i _ => (hcomp i).smul contDiffOn_const
  rw [show (3 : ℕ∞ω) = 2 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen V.isOpen]
  refine ⟨(hu.differentiableOn (by norm_num)).mono (hVU.trans (hUΩ.trans hΩW)), (by simp), ?_⟩
  rw [show fderiv ℝ u = T ∘ a from funext fun x => (toDual_gradient (f := u) (x := x)).symm]
  exact T.contDiff.comp_contDiffOn hAV

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_three_of_gradient_linear_divergence
