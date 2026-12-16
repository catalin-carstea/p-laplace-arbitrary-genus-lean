import CoordinatePiola
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem integral_piDivergence_eq_zero
    {J : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hd : Differentiable ℝ J)
    (hc : HasCompactSupport J)
    (hi : Integrable (fun x => ∑ i, fderiv ℝ J x (Pi.single i 1) i)) :
    (∫ x, ∑ i, fderiv ℝ J x (Pi.single i 1) i) = 0 := by
  obtain ⟨R, hR, hbound⟩ := hc.isBounded.exists_pos_norm_lt
  let a : Fin 2 → ℝ := fun _ => -R
  let b : Fin 2 → ℝ := fun _ => R
  have hab : a ≤ b := fun _ => neg_le_self hR.le
  have hbox : tsupport J ⊆ Icc a b := by
    intro x hx
    have hn := hbound x hx
    exact ⟨fun i => (abs_lt.mp ((norm_le_pi_norm x i).trans_lt hn)).1.le,
      fun i => (abs_lt.mp ((norm_le_pi_norm x i).trans_lt hn)).2.le⟩
  have hface (i : Fin 2) (t : ℝ) (ht : |t| = R) (y : Fin 1 → ℝ) :
      J (i.insertNth t y) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have hn := (norm_le_pi_norm (i.insertNth (α := fun _ => ℝ) t y) i).trans_lt (hbound _ hx)
    simp [ht] at hn
  have hnon : ∀ᵐ x, x ∉ Icc a b → (∑ i, (fderiv ℝ J x (Pi.single i 1)) i) = 0 :=
    Eventually.of_forall fun x hx => by
      simp [fderiv_of_notMem_tsupport ℝ fun hs => hx (hbox hs)]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hnon]
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable a b hab J (fderiv ℝ J)
    ∅ Set.countable_empty hd.continuous.continuousOn (fun x _ => (hd x).hasFDerivAt) hi.integrableOn
  simpa only [a, b, hface _ R (abs_of_pos hR), hface _ (-R) (by rw [abs_neg, abs_of_pos hR]),
    Pi.zero_apply, integral_zero, sub_self, Finset.sum_const_zero] using hdiv

/-- The compactly supported coordinate divergence integrates to zero when
the vector field is differentiable and its divergence is integrable. -/
theorem integral_coordinateDivergence_eq_zero
    {J : E → E} (hd : Differentiable ℝ J) (hc : HasCompactSupport J)
    (hi : Integrable (coordinateDivergence J)) : (∫ x, coordinateDivergence J x) = 0 := by
  let eL : E ≃L[ℝ] (Fin 2 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  let W : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => eL (J (eL.symm y))
  have hD : Differentiable ℝ W := eL.differentiable.comp (hd.comp eL.symm.differentiable)
  have hC : HasCompactSupport W := (hc.comp_homeomorph eL.symm.toHomeomorph).comp_left eL.map_zero
  have hmp : MeasurePreserving eL.symm volume volume := PiLp.volume_preserving_toLp (Fin 2)
  have hm : MeasurableEmbedding eL.symm := eL.symm.toHomeomorph.measurableEmbedding
  have heq (y : Fin 2 → ℝ) :
      (∑ i, fderiv ℝ W y (Pi.single i 1) i) = coordinateDivergence J (eL.symm y) := by
    rw [coordinateDivergence_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    let ev : E →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp eL.toContinuousLinearMap
    have hW := (eL.hasFDerivAt.comp y
      ((hd (eL.symm y)).hasFDerivAt.comp y eL.symm.hasFDerivAt)).fderiv
    have hJ := (ev.hasFDerivAt.comp (eL.symm y) (hd (eL.symm y)).hasFDerivAt).fderiv
    change fderiv ℝ W y _ i = fderiv ℝ (ev ∘ J) (eL.symm y) (e i)
    change fderiv ℝ W y = _ at hW
    rw [hW, hJ]
    have he : eL.symm (Pi.single i 1) = e i := by
      rw [EuclideanSpace.basisFun_apply]
      rfl
    change ev (fderiv ℝ J (eL.symm y) (eL.symm (Pi.single i 1))) =
      ev (fderiv ℝ J (eL.symm y) (e i))
    rw [he]
  have hi' : Integrable (fun y => coordinateDivergence J (eL.symm y)) :=
    (hmp.integrable_comp_emb hm).2 hi
  have hiW : Integrable (fun y => ∑ i, fderiv ℝ W y (Pi.single i 1) i) := by
    simpa only [heq] using hi'
  have hW := integral_piDivergence_eq_zero hD hC hiW
  simpa only [heq, hmp.integral_comp hm (coordinateDivergence J)] using hW

private theorem coordinateDivergence_smul_at {φ : E → ℝ} {J : E → E} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hJ : DifferentiableAt ℝ J x) :
    coordinateDivergence (fun y => φ y • J y) x =
      fderiv ℝ φ x (J x) + φ x * coordinateDivergence J x := by
  rw [coordinateDivergence_eq_sum, coordinateDivergence_eq_sum, Finset.mul_sum]
  have h (i : Fin 2) :
      fderiv ℝ (fun y => (φ y • J y) i) x (e i) =
        J x i * fderiv ℝ φ x (e i) + φ x * fderiv ℝ (fun y => J y i) x (e i) := by
    let ev : E →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap
    have hj : DifferentiableAt ℝ (fun y => J y i) x := ev.differentiableAt.comp x hJ
    change fderiv ℝ (fun y => φ y * J y i) x (e i) = _
    have hmul := (hφ.hasFDerivAt.mul hj.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => φ y * J y i) x = _ at hmul
    rw [hmul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp only [h, Finset.sum_add_distrib]
  congr 1
  have hre := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (J x)
  simp only [EuclideanSpace.basisFun_repr] at hre
  conv_rhs => rw [← hre, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Integration by parts for a differentiable chart flux with continuous
divergence and a compactly supported (C^1) test. -/
theorem setIntegral_fderiv_eq_neg_mul_of_coordinateDivergence
    {Ω : Set E} (hΩ : IsOpen Ω) {J : E → E} (hJ : DifferentiableOn ℝ J Ω)
    {S : E → ℝ} (hS : ContinuousOn S Ω) (hdiv : ∀ x ∈ Ω, coordinateDivergence J x = S x)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    (∫ x in Ω, fderiv ℝ φ x (J x)) = -(∫ x in Ω, φ x * S x) := by
  let V (x : E) := φ x • J x
  let F (x : E) := fderiv ℝ φ x (J x)
  let P (x : E) := φ x * S x
  have hv : Differentiable ℝ V := by
    intro x
    by_cases hx : x ∈ Ω
    · exact (hφ.differentiable one_ne_zero x).smul ((hJ x hx).differentiableAt (hΩ.mem_nhds hx))
    · have hφzero := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hφs h))
      have heq : V =ᶠ[𝓝 x] (fun _ => (0 : E)) := hφzero.mono fun y hy => by
        simp [V, hy]
      exact (differentiableAt_const _).congr_of_eventuallyEq heq
  have hvc : HasCompactSupport V := hφc.smul_right
  have heq (x : E) : coordinateDivergence V x = F x + P x := by
    by_cases hx : x ∈ Ω
    · rw [coordinateDivergence_smul_at (hφ.differentiable one_ne_zero x)
        ((hJ x hx).differentiableAt (hΩ.mem_nhds hx)), hdiv x hx]
    · have hφzero : x ∉ tsupport φ := fun h => hx (hφs h)
      have hvzero : x ∉ tsupport V := fun h => hφzero (tsupport_smul_subset_left φ J h)
      rw [coordinateDivergence_eq_sum]
      have hzero (i : Fin 2) : fderiv ℝ (fun y => V y i) x = 0 := by
        have hev : (fun y => V y i) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          (notMem_tsupport_iff_eventuallyEq.mp hvzero).mono fun y hy => by simp [hy]
        simpa using hev.fderiv_eq (𝕜 := ℝ)
      simp [F, P, hzero, fderiv_of_notMem_tsupport ℝ hφzero, image_eq_zero_of_notMem_tsupport hφzero]
  have hFout {x : E} (hx : x ∉ tsupport φ) : F x = 0 := by simp [F, fderiv_of_notMem_tsupport ℝ hx]
  have hFc : HasCompactSupport F := hφc.mono' fun x hx => by
    by_contra hn
    exact hx (hFout hn)
  have hFcont : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ Ω
    · exact (hφ.continuous_fderiv one_ne_zero).continuousAt.clm_apply
        ((hJ x hx).continuousWithinAt.continuousAt (hΩ.mem_nhds hx))
    · have hx' : x ∈ (tsupport φ)ᶜ := fun h => hx (hφs h)
      have he : F =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        ((isClosed_tsupport φ).isOpen_compl.eventually_mem hx').mono fun _ hy => hFout hy
      exact continuousAt_const.congr he.symm
  have hPout {x : E} (hx : x ∉ tsupport φ) : P x = 0 := by
    simp [P, image_eq_zero_of_notMem_tsupport hx]
  have hPc : HasCompactSupport P := hφc.mono' fun x hx => by
    by_contra hn
    exact hx (hPout hn)
  have hPcont : Continuous P := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ Ω
    · exact hφ.continuous.continuousAt.mul ((hS x hx).continuousAt (hΩ.mem_nhds hx))
    · have hx' : x ∈ (tsupport φ)ᶜ := fun h => hx (hφs h)
      have he : P =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        ((isClosed_tsupport φ).isOpen_compl.eventually_mem hx').mono fun _ hy => hPout hy
      exact continuousAt_const.congr he.symm
  have hFi : Integrable F := hFcont.integrable_of_hasCompactSupport hFc
  have hPi : Integrable P := hPcont.integrable_of_hasCompactSupport hPc
  have hi : Integrable (coordinateDivergence V) := by
    rw [funext heq]
    exact hFi.add hPi
  have hzero := integral_coordinateDivergence_eq_zero hv hvc hi
  have hout : ∀ᵐ x, x ∉ Ω → F x + P x = 0 :=
    Eventually.of_forall fun x hx => by
      rw [hFout (fun h => hx (hφs h)), hPout (fun h => hx (hφs h)), add_zero]
  have htotal : (∫ x in Ω, F x + P x) = 0 := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero hout]
    simpa only [heq] using hzero
  rw [integral_add hFi.integrableOn hPi.integrableOn] at htotal
  exact eq_neg_of_add_eq_zero_left htotal

/-- A differentiable flux of zero pointwise divergence on an open chart
annihilates each compactly supported (C^1) test differential. -/
theorem setIntegral_fderiv_eq_zero_of_coordinateDivergence_eq_zero
    {Ω : Set E} (hΩ : IsOpen Ω) {J : E → E} (hJ : DifferentiableOn ℝ J Ω)
    (hdiv : ∀ x ∈ Ω, coordinateDivergence J x = 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    (∫ x in Ω, fderiv ℝ φ x (J x)) = 0 := by
  simpa only [mul_zero, integral_zero, neg_zero] using
    (setIntegral_fderiv_eq_neg_mul_of_coordinateDivergence hΩ hJ continuousOn_const hdiv hφ hφc hφs)

end PLaplaceGenus

#print axioms PLaplaceGenus.integral_coordinateDivergence_eq_zero
#print axioms PLaplaceGenus.setIntegral_fderiv_eq_neg_mul_of_coordinateDivergence
#print axioms PLaplaceGenus.setIntegral_fderiv_eq_zero_of_coordinateDivergence_eq_zero
