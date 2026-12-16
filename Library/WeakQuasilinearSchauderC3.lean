import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Matrix.Normed
import GradientLinearDivergenceSchauderStep
import HolderDerivativeComposition
import WeakGradientLinearizedLaw

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric Matrix TauCeti TauCeti.PDE Function
open scoped NNReal ENNReal ContDiff Gradient Distributions InnerProductSpace Matrix.Norms.Elementwise

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev M := E →L[ℝ] E
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 12500000 in
/-- Bootstrap the actual nonlinear equation from a Hölder Hessian to
the C³ potential needed by the winding and critical-point callers. -/
theorem contDiffOn_three_of_weak_quasilinear_flux_of_holderHessian
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {W Ω U V : Opens E} (hUΩ : U ≤ Ω) (hVU : V ≤ U)
    {x : E} {r R δ : ℝ} (hU : (U : Set E) = ball x r) (hΩ : (Ω : Set E) = ball x R)
    (hr : 0 ≤ r) (hrR : r < R) (hδ : 0 < δ) (hδVU : thickening δ (V : Set E) ⊆ U)
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W)
    (hKΩ : closedBall x R ⊆ interior K)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    {A : E → X} (hA : ContDiffOn ℝ 3 A W)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u W) {ku : ℝ≥0}
    (hDu : HolderOnWith ku α (fderiv ℝ (∇ u)) K)
    {G : X × E → E} {S : Set (X × E)} (hS : IsOpen S)
    (hG : ContDiffOn ℝ 3 G S) (hAS : MapsTo (fun y => (A y, ∇ u y)) W S)
    (hcoercive : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (fun z => G (A y,z)) (∇ u y) v⟫_ℝ)
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ y in (Ω : Set E),
      fderiv ℝ (φ : E → ℝ) y (G (A y, ∇ u y)) = 0) :
    ContDiffOn ℝ 3 u V := by
  have hΩW : (Ω : Set E) ⊆ W :=
    (show (Ω : Set E) ⊆ closedBall x R from hΩ ▸ ball_subset_closedBall).trans
      (hKΩ.trans (interior_subset.trans hKW))
  let a := ∇ u
  let Z := fun y => (A y,a y)
  let F := fun y => fderiv ℝ G (Z y)
  let DA := fderiv ℝ A
  let P := fun y => (F y).comp (ContinuousLinearMap.inr ℝ X E)
  let B := fun (i : Fin 2) y => -F y (DA y (e i), 0)
  let Td := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have ha : ContDiffOn ℝ 1 a W :=
    Td.contDiff.comp_contDiffOn (hu.fderiv_of_isOpen W.isOpen (by norm_num))
  have hA1 : ContDiffOn ℝ 1 A W := hA.of_le (by norm_num)
  have hZ : ContDiffOn ℝ 1 Z W := hA1.prodMk ha
  have hDA : ContDiffOn ℝ 2 DA W := hA.fderiv_of_isOpen W.isOpen (by norm_num)
  have hG1 : ContDiffOn ℝ 2 (fderiv ℝ G) S := hG.fderiv_of_isOpen hS (by norm_num)
  have hF : ContDiffOn ℝ 1 F W := (hG1.of_le (by norm_num)).comp hZ hAS
  obtain ⟨kA, hkA⟩ := exists_holderOnWith_of_contDiffOn_compact hα₁.le hK W.isOpen hKW
    (hDA.of_le (by norm_num))
  have hZD := holderOnWith_prodMk_of_sameExponent hkA hDu
  let ZD := ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E) (F := X) (G := E) ℝ
  have hZD' : HolderOnWith (kA + ku) α (fderiv ℝ Z) K := by
    refine holderOnWith_congr_eqOn (ZD.isometry.comp_holderOnWith hZD) fun y hy => ?_
    exact ((hA1.differentiableOn one_ne_zero).differentiableAt (W.isOpen.mem_nhds (hKW hy))).fderiv_prodMk
      ((ha.differentiableOn one_ne_zero).differentiableAt (W.isOpen.mem_nhds (hKW hy)))
  obtain ⟨kF, hkF⟩ := exists_holderOnWith_fderiv_comp_of_contDiffOn_compact
    hK W.isOpen hKW hS hZ hG1 (fun y hy => hAS (hKW hy)) hα hα₁.le hZD'
  let readP := (ContinuousLinearMap.compL ℝ E (X × E) E).flip (ContinuousLinearMap.inr ℝ X E)
  have hP : ContDiffOn ℝ 1 P W := readP.contDiff.comp_contDiffOn hF
  obtain ⟨kP, hkP⟩ := exists_holderOnWith_fderiv_comp_of_contDiffOn_compact
    hK W.isOpen hKW isOpen_univ hF readP.contDiff.contDiffOn (fun _ _ => mem_univ _) hα hα₁.le hkF
  obtain ⟨kDA, hkDA⟩ := exists_holderOnWith_of_contDiffOn_compact hα₁.le hK W.isOpen hKW
    (hDA.fderiv_of_isOpen W.isOpen (by norm_num) : ContDiffOn ℝ 1 (fderiv ℝ DA) W)
  let Y := ((X × E) →L[ℝ] E) × (E →L[ℝ] X)
  let Q := fun y => (F y,DA y)
  let readB := fun (i : Fin 2) (z : Y) => -z.1 (z.2 (e i), 0)
  have hReadB (i : Fin 2) : ContDiff ℝ 2 (readB i) := by
    exact (contDiff_fst.clm_apply (((ContinuousLinearMap.apply ℝ X (e i)).contDiff.comp
      contDiff_snd).prodMk contDiff_const)).neg
  have hDA1 := hDA.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hQ : ContDiffOn ℝ 1 Q W := hF.prodMk hDA1
  let QD := ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E) (F := (X × E) →L[ℝ] E) (G := E →L[ℝ] X) ℝ
  have hkQ : HolderOnWith (kF + kDA) α (fderiv ℝ Q) K := by
    refine holderOnWith_congr_eqOn (QD.isometry.comp_holderOnWith
      (holderOnWith_prodMk_of_sameExponent hkF hkDA)) fun y hy => ?_
    exact ((hF.differentiableOn one_ne_zero).differentiableAt (W.isOpen.mem_nhds (hKW hy))).fderiv_prodMk
      ((hDA1.differentiableOn one_ne_zero).differentiableAt (W.isOpen.mem_nhds (hKW hy)))
  have hB (i : Fin 2) : ContDiffOn ℝ 1 (B i) W :=
    ((hReadB i).of_le (by norm_num)).comp_contDiffOn hQ
  have hkB (i : Fin 2) : ∃ kB : ℝ≥0, HolderOnWith kB α (fderiv ℝ (B i)) K :=
    exists_holderOnWith_fderiv_comp_of_contDiffOn_compact hK W.isOpen hKW isOpen_univ
      hQ (hReadB i).contDiffOn (fun _ _ => mem_univ _) hα hα₁.le hkQ
  choose kB hkB using hkB
  have hDiff (y : E) (hy : y ∈ W) : DifferentiableAt ℝ G (Z y) :=
    (hG.differentiableOn (by norm_num)).differentiableAt (hS.mem_nhds (hAS hy))
  have hp (y : E) (hy : y ∈ W) :
      P y = fderiv ℝ (fun z => G (A y,z)) (a y) := by
    have hi : HasFDerivAt (fun z => (A y,z)) (ContinuousLinearMap.inr ℝ X E) (a y) := by
      convert (hasFDerivAt_const (A y) (a y)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (a y)) using 1
      · rfl
      · ext z <;> simp
    exact ((hDiff y hy).hasFDerivAt.comp (a y) hi).fderiv.symm
  have hb (i : Fin 2) (y : E) (hy : y ∈ W) :
      -B i y = fderiv ℝ (fun C => G (C,a y)) (A y) (DA y (e i)) := by
    have hi : HasFDerivAt (fun z => (z,a y)) (ContinuousLinearMap.inl ℝ X E) (A y) := by
      convert (hasFDerivAt_id (𝕜 := ℝ) (A y)).prodMk (hasFDerivAt_const (a y) (A y)) using 1
      · rfl
      · ext z <;> simp
    have hh := ((hDiff y hy).hasFDerivAt.comp (A y) hi).fderiv
    change fderiv ℝ (fun z => G (z,a y)) (A y) = _ at hh
    rw [hh]
    simp [B, F, Z]
  obtain ⟨c, hc, hlower⟩ := hcoercive
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn (hP.continuousOn.mono hKW)
  have hell : UniformlyEllipticOn K (linearDivergenceMatrix ∘ P) c (max c N) := by
    refine ⟨hc, le_max_left _ _, fun y hy => ⟨fun v => ?_, fun v w => ?_⟩⟩
    · rw [← matrixBilinearForm_self, matrixBilinearForm_apply, ← Matrix.inner_toEuclideanCLM]
      rw [Function.comp_apply, toEuclideanCLM_linearDivergenceMatrix, hp y (hKW hy)]
      exact hlower y hy v
    · rw [← Matrix.inner_toEuclideanCLM, Function.comp_apply, toEuclideanCLM_linearDivergenceMatrix]
      calc
        _ ≤ ‖v‖ * ‖P y w‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v‖ * (max c N * ‖w‖) := mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            ((hN y hy).trans (le_max_right _ _)) (norm_nonneg _))) (norm_nonneg _)
        _ = _ := by ring
  have hJ : HasWeakFDerivOn Vol Ω (G ∘ Z)
      (fun y => (F y).comp ((DA y).prod (fderiv ℝ a y))) := by
    have hJS := (hG.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).comp hZ hAS
    apply ((hJS.mono hΩW).hasWeakFDerivOn_fderiv).congr_ae_deriv
    filter_upwards [ae_restrict_mem (μ := Vol) Ω.isOpen.measurableSet] with y hy
    have hyW := hΩW hy
    have hZDiff := (hZ.differentiableOn one_ne_zero).differentiableAt (W.isOpen.mem_nhds hyW)
    rw [((hDiff y hyW).hasFDerivAt.comp y hZDiff.hasFDerivAt).fderiv]
    congr 1
    exact ((hA1.differentiableOn one_ne_zero).differentiableAt (W.isOpen.mem_nhds hyW)).fderiv_prodMk
      ((ha.differentiableOn one_ne_zero).differentiableAt (W.isOpen.mem_nhds hyW))
  have huWeak : HasWeakFDerivOn Vol Ω u (fun y => innerSL ℝ (a y)) :=
    (((hu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).mono hΩW).hasWeakFDerivOn_fderiv).congr_ae_deriv
      (Eventually.of_forall fun y => (toDual_gradient (f := u) (x := y)).symm)
  have hDWeak : HasWeakFDerivOn Vol Ω a (fderiv ℝ a) := (ha.mono hΩW).hasWeakFDerivOn_fderiv
  have hGa : ∀ᵐ y ∂(Vol).restrict (Ω : Set E), DifferentiableAt ℝ G (A y,a y) :=
    (ae_restrict_mem (μ := Vol) Ω.isOpen.measurableSet).mono fun y hy => hDiff y (hΩW hy)
  have hLaw (i : Fin 2) (φ : 𝓓(Ω, ℝ)) : (∫ y in (Ω : Set E), fderiv ℝ (φ : E → ℝ) y
      (P y (fderiv ℝ a y (e i)) - B i y)) = 0 := by
    refine (integral_congr_ae ?_).trans
      ((weak_gradientComponent_linearized_flux_law huWeak hDWeak hGa hJ hweak e (e i)).2 φ)
    filter_upwards [ae_restrict_mem (μ := Vol) Ω.isOpen.measurableSet] with y hy
    rw [sub_eq_add_neg, hp y (hΩW hy), hb i y (hΩW hy), add_comm]
  exact contDiffOn_three_of_gradient_linear_divergence hUΩ hVU hU hΩ hr hrR hδ hδVU
    hK hKW hKΩ hα hα₁ hell hP hB hkP hkB hu hDu hLaw

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_three_of_weak_quasilinear_flux_of_holderHessian
