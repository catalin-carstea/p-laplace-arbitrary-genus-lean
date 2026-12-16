import LinearizedGradientSchauder
import WeakGradientComponentDerivative
import Mathlib.MeasureTheory.Measure.OpenPos
import HolderCompactComposition

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Matrix
open scoped NNReal ENNReal ContDiff Gradient Distributions InnerProductSpace Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)

private abbrev matrixAct (A : Matrix (Fin 2) (Fin 2) ℝ) : E →L[ℝ] E :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

private theorem matrixBilinearForm_eq_inner_matrixAct (A : Matrix (Fin 2) (Fin 2) ℝ) (v w : E) :
    PDE.matrixBilinearForm A v w = ⟪matrixAct A w, v⟫_ℝ := by
  rw [PDE.matrixBilinearForm_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

set_option maxHeartbeats 8000000 in
/-- A C¹ function whose Sobolev gradient components satisfy actual
elliptic divergence-form equations with Hölder coefficients and
forcing is C² on the smaller patch. The linear equation is checked
at the actual weak derivative, not assigned as a classical premise. -/
theorem contDiffOn_two_and_holder_gradientDerivative_of_weak_gradient_linearized_holder
    {Ω V : Opens E} (hV : V ≤ Ω) {R : ℝ} (hR : 0 < R)
    (hRV : thickening R (V : Set E) ⊆ Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    {A : E → Matrix (Fin 2) (Fin 2) ℝ} {B : Fin 2 → E → E} {kA : ℝ≥0} {kB : Fin 2 → ℝ≥0}
    {lam Lam : ℝ} (hell : PDE.UniformlyEllipticOn (V : Set E) A lam Lam)
    (hA : HolderOnWith kA α (fun x => PDE.matrixBilinearForm (A x)) (thickening R (V : Set E)))
    (hB : ∀ i, HolderOnWith (kB i) α (B i) (thickening R (V : Set E)))
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) {D : E → E →L[ℝ] E}
    (hD : HasWeakFDerivOn Vol Ω (∇ u) D)
    (hLp : MemLp (∇ u) 2 ((Vol).restrict (Ω : Set E)))
    (hDLp : MemLp D 2 ((Vol).restrict (Ω : Set E)))
    (hBLp : ∀ i, MemLp (B i) 2 ((Vol).restrict (Ω : Set E)))
    (hALp : ∀ i, MemLp (fun x => matrixAct (A x) (D x (e i))) 2 ((Vol).restrict (Ω : Set E)))
    (hLaw : ∀ (i : Fin 2) (φ : 𝓓(Ω, ℝ)), ∫ x in (Ω : Set E),
      fderiv ℝ (φ : E → ℝ) x (matrixAct (A x) (D x (e i)) - B i x) = 0) :
    ContDiffOn ℝ 2 u V ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (∇ u)) V := by
  let ν := (Vol).restrict (Ω : Set E)
  let a := ∇ u
  have huD : HasWeakFDerivOn Vol Ω u (fun x => innerSL ℝ (a x)) := by
    refine hu.hasWeakFDerivOn_fderiv.congr_ae_deriv (Eventually.of_forall fun x => ?_)
    exact (toDual_gradient (f := u) (x := x)).symm
  let v := fun (i : Fin 2) x => ⟪a x, e i⟫_ℝ
  have hcomp (i : Fin 2) : ContDiffOn ℝ 1 (v i) V ∧
      ∃ K : ℝ≥0, HolderOnWith K α (∇ (v i)) V := by
    let J := fun x => matrixAct (A x) (D x (e i))
    let L := (innerSL ℝ).flip (e i)
    let ev := ContinuousLinearMap.apply ℝ E (e i)
    let ℓ : E →L[ℝ] (E →L[ℝ] ℝ) := innerSL ℝ
    let DL := ℓ.comp ev
    have hD2 : MemLp (fun x => innerSL ℝ (D x (e i))) 2 ν := DL.comp_memLp' hDLp
    obtain ⟨w, hwval, hwgrad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      (L.comp_memLp' hLp) hD2 (hasWeakFDerivOn_gradientComponent huD hD (e i))
    have hwGrad : (W1p.gradient w : E → E) =ᵐ[ν] fun x => D x (e i) := by
      filter_upwards [hwgrad] with x hx
      exact hx.trans ((InnerProductSpace.toDual ℝ E).symm_apply_apply (D x (e i)))
    have hwEnergy (φ : 𝓓(Ω, ℝ)) :
        PDE.energyFormH1 A 0 0 w (W1p.ofTestFunctionₗ Vol Ω 2 φ) =
          ∫ x in (Ω : Set E), ⟪B i x, ∇ (φ : E → ℝ) x⟫_ℝ := by
      let ψ := W1p.ofTestFunctionₗ Vol Ω 2 φ
      have hψ : (W1p.gradient ψ : E → E) =ᵐ[ν] ∇ (φ : E → ℝ) := by
        rw [show W1p.gradient ψ = _ from W1p.gradient_ofTestFunctionₗ φ]
        exact gradientTestFunctionLp_apply_ae (mu := Vol) 2 φ
      have hφ : MemLp (∇ (φ : E → ℝ)) 2 ν := (Lp.memLp (W1p.gradient ψ)).ae_eq hψ
      have hInt (g : E → E) (hg : MemLp g 2 ν) :
          Integrable (fun x => ⟪g x, ∇ (φ : E → ℝ) x⟫_ℝ) ν := by
        exact memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hg hφ)
      have hAE : PDE.energyFormH1 A 0 0 w ψ = ∫ x in (Ω : Set E), ⟪J x, ∇ (φ : E → ℝ) x⟫_ℝ := by
        rw [PDE.energyFormH1_zero_zero_eq_setIntegral]
        apply integral_congr_ae
        filter_upwards [hwGrad, hψ] with x hx hxφ
        rw [hx, hxφ, matrixBilinearForm_eq_inner_matrixAct]
      have hzero := hLaw i φ
      have hSplit : (∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x (J x - B i x)) =
          (∫ x in (Ω : Set E), ⟪J x, ∇ (φ : E → ℝ) x⟫_ℝ) -
            ∫ x in (Ω : Set E), ⟪B i x, ∇ (φ : E → ℝ) x⟫_ℝ := by
        rw [← integral_sub (hInt J (hALp i)) (hInt (B i) (hBLp i))]
        apply integral_congr_ae
        filter_upwards with x
        rw [← inner_sub_left, real_inner_comm, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
      exact hAE.trans (sub_eq_zero.1 (hSplit.symm.trans hzero))
    obtain ⟨f, hf, hfEq, _, K, hHolder⟩ := exists_contDiffOn_one_and_holderGradient_of_divergenceForm_holder hV hR hRV hα hα₁
      hell hA (hB i) w hwEnergy
    have haC : ContinuousOn a V :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
        ((hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).mono hV)
    have hea : (fun x => ⟪a x, e i⟫_ℝ) =ᵐ[(Vol).restrict (V : Set E)] f :=
      Filter.EventuallyEq.trans (Filter.EventuallyEq.symm (ae_mono (Measure.restrict_mono_set Vol hV) hwval)) hfEq
    have hAi : EqOn (fun x => ⟪a x, e i⟫_ℝ) f V :=
      Measure.eqOn_open_of_ae_eq hea V.isOpen (L.continuous.comp_continuousOn haC) hf.continuousOn
    refine ⟨hf.congr hAi, K, holderOnWith_congr_eqOn hHolder (fun x hx => ?_)⟩
    exact (hAi.eventuallyEq_of_mem (V.isOpen.mem_nhds hx)).gradient_eq
  have hVec : a = fun x => ∑ i, ⟪a x, e i⟫_ℝ • e i := by
    funext x
    conv_lhs => rw [← e.sum_repr (a x)]
    simp only [e.repr_apply_apply, real_inner_comm (e _)]
  have hc : ContDiffOn ℝ 1 a V := by
    rw [hVec]
    exact ContDiffOn.sum (s := Finset.univ) fun i _ => (hcomp i).1.smul contDiffOn_const
  have hC2 : ContDiffOn ℝ 2 u V := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen V.isOpen]
    refine ⟨(hu.differentiableOn one_ne_zero).mono hV, (by simp), ?_⟩
    rw [show fderiv ℝ u = (innerSL ℝ) ∘ a from funext fun x => (toDual_gradient (f := u) (x := x)).symm]
    exact (innerSL ℝ).contDiff.comp_contDiffOn hc
  refine ⟨hC2, ?_⟩
  let read := fun i => ((ContinuousLinearMap.smulRightL ℝ E E).flip (e i)).comp (innerSL ℝ)
  have hDread (x : E) (hx : x ∈ V) :
      fderiv ℝ a x = read 0 (∇ (v 0) x) + read 1 (∇ (v 1) x) := by
    have hi (i : Fin 2) : HasFDerivAt (fun z => v i z • e i) (read i (∇ (v i) x)) x := by
      have hd := ((hcomp i).1.differentiableOn one_ne_zero).differentiableAt (V.isOpen.mem_nhds hx)
      rw [show read i (∇ (v i) x) = (fderiv ℝ (v i) x).smulRight (e i) by
        change (innerSL ℝ (∇ (v i) x)).smulRight (e i) = _
        rw [← show (InnerProductSpace.toDual ℝ E) (∇ (v i) x) = fderiv ℝ (v i) x from toDual_gradient]
        rfl]
      exact hd.hasFDerivAt.smul_const (e i)
    have haEq : a = fun z => v 0 z • e 0 + v 1 z • e 1 := by
      rw [hVec]
      funext z
      rw [Fin.sum_univ_two]
    rw [haEq]
    exact ((hi 0).add (hi 1)).fderiv
  choose kGrad hkGrad using fun i => (hcomp i).2
  have hRead (i : Fin 2) : HolderOnWith (‖read i‖₊ * kGrad i) α (fun z => read i (∇ (v i) z)) V := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    have hLip := (read i).lipschitzWith.dist_le_mul (∇ (v i) x) (∇ (v i) y)
    exact hLip.trans (by
      rw [NNReal.coe_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hkGrad i).dist_le hx hy) (norm_nonneg _))
  exact ⟨_, holderOnWith_congr_eqOn ((hRead 0).add (hRead 1)) hDread⟩

theorem contDiffOn_two_of_weak_gradient_linearized_holder
    {Ω V : Opens E} (hV : V ≤ Ω) {R : ℝ} (hR : 0 < R)
    (hRV : thickening R (V : Set E) ⊆ Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    {A : E → Matrix (Fin 2) (Fin 2) ℝ} {B : Fin 2 → E → E} {kA : ℝ≥0} {kB : Fin 2 → ℝ≥0}
    {lam Lam : ℝ} (hell : PDE.UniformlyEllipticOn (V : Set E) A lam Lam)
    (hA : HolderOnWith kA α (fun x => PDE.matrixBilinearForm (A x)) (thickening R (V : Set E)))
    (hB : ∀ i, HolderOnWith (kB i) α (B i) (thickening R (V : Set E)))
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) {D : E → E →L[ℝ] E}
    (hD : HasWeakFDerivOn Vol Ω (∇ u) D)
    (hLp : MemLp (∇ u) 2 ((Vol).restrict (Ω : Set E)))
    (hDLp : MemLp D 2 ((Vol).restrict (Ω : Set E)))
    (hBLp : ∀ i, MemLp (B i) 2 ((Vol).restrict (Ω : Set E)))
    (hALp : ∀ i, MemLp (fun x => matrixAct (A x) (D x (e i))) 2 ((Vol).restrict (Ω : Set E)))
    (hLaw : ∀ (i : Fin 2) (φ : 𝓓(Ω, ℝ)), ∫ x in (Ω : Set E),
      fderiv ℝ (φ : E → ℝ) x (matrixAct (A x) (D x (e i)) - B i x) = 0) :
    ContDiffOn ℝ 2 u V := by
  exact (contDiffOn_two_and_holder_gradientDerivative_of_weak_gradient_linearized_holder
    hV hR hRV hα hα₁ hell hA hB hu hD hLp hDLp hBLp hALp hLaw).1

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_two_and_holder_gradientDerivative_of_weak_gradient_linearized_holder
