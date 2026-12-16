import ReconstructionBootstrapMixed
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical

/-!
# Reconstruction, task 2: the normal flux component is `C¹`

`rb_flux_normal_hasFDerivAt` (ours): let `H` be a continuous covector field on an open set,
weakly divergence free, whose tangential derivative `∂₁H = L` exists and is continuous. Then the
normal component `H₀` is `C¹`, with gradient `(-L₁, L₀)`. This is the manuscript's
"the equation now gives `∂₂P₂(q, ∂u) = -∂₁P₁(q, ∂u)` in distributions, with a Hölder continuous
right hand side. The tangential derivative of `P₂(q, ∂u)` is also Hölder continuous. Hence this
flux component is `C^{1,β'}`" (with the normal coordinate numbered `0` here).

The weak gradient of `H₀` is computed by integrating by parts along the tangential direction,
and Tau Ceti's `TauCeti.HasWeakFDerivOn.hasFDerivAt_of_continuousOn` (a continuous function with
a continuous weak gradient is `C¹`) concludes.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology Distributions

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem rb_chartPlane_eq_sum (y : ChartPlane) : y = y 0 • e 0 + y 1 • e 1 := by
  ext j
  fin_cases j <;> simp [EuclideanSpace.basisFun_apply]

theorem rb_fderiv_apply_eq_sum (A : ChartPlane →L[ℝ] ℝ) (y : ChartPlane) :
    A y = y 0 * A (e 0) + y 1 * A (e 1) := by
  conv_lhs => rw [rb_chartPlane_eq_sum y]
  simp

theorem rbLin_apply (ξ : Covector) (y : ChartPlane) : rbLin ξ y = ξ 0 * y 0 + ξ 1 * y 1 := by
  rw [rb_fderiv_apply_eq_sum, rbLin_apply_basis, rbLin_apply_basis]
  ring

/-- **The normal flux component is `C¹`.** -/
theorem rb_flux_normal_hasFDerivAt {O : Set ChartPlane} (hO : IsOpen O)
    {H L : ChartPlane → Covector} (hHc : ContinuousOn H O)
    (hH : ∀ x ∈ O, HasLineDerivAt ℝ H (L x) x (e 1)) (hLc : ContinuousOn L O)
    (hweak : ∀ φ : ChartPlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∫ x in O, fderiv ℝ φ x (WithLp.toLp 2 (H x))) = 0) :
    ∀ x ∈ O, HasFDerivAt (fun y => H y 0) (rbLin ![-(L x 1), L x 0]) x := by
  set Ω : TopologicalSpace.Opens ChartPlane := ⟨O, hO⟩
  have hHi (i : Fin 2) : ContinuousOn (fun x => H x i) O :=
    (continuous_apply i).comp_continuousOn hHc
  have hLi (i : Fin 2) : ContinuousOn (fun x => L x i) O :=
    (continuous_apply i).comp_continuousOn hLc
  have hHl (i : Fin 2) : ∀ x ∈ O, HasLineDerivAt ℝ (fun y => H y i) (L x i) x (e 1) :=
    fun x hx => (hasDerivAt_pi.1 (hH x hx)) i
  -- integration by parts along `e₁` against a test function
  have hibp : ∀ (φ : ChartPlane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∀ i : Fin 2, ∫ x, H x i * fderiv ℝ φ x (e 1) = -∫ x, L x i * φ x := by
    intro φ hφ hφc hφO i
    have hφ1 : ∀ v, Continuous fun x => fderiv ℝ φ x v := fun v =>
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (v := e 1)
      (f := fun y => H y i) (f' := fun y => L y i) (g := φ) (g' := fun y => fderiv ℝ φ y (e 1))
      (rb_integrable_of_tsupport hφc (((hLi i).mono hφO).mul hφ.continuous.continuousOn)
        fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
      (rb_integrable_of_tsupport hφc (((hHi i).mono hφO).mul (hφ1 _).continuousOn)
        fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx])
      (rb_integrable_of_tsupport hφc (((hHi i).mono hφO).mul hφ.continuous.continuousOn)
        fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
      (fun x hx => hHl i x (hφO hx))
      (fun x _ => ((hφ.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt (e 1))
    simpa using h
  -- the weak equation, componentwise
  have hsplit : ∀ (φ : ChartPlane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∫ x, H x 0 * fderiv ℝ φ x (e 0) = ∫ x, L x 1 * φ x := by
    intro φ hφ hφc hφO
    have hφ1 : ∀ v, Continuous fun x => fderiv ℝ φ x v := fun v =>
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hint (i : Fin 2) : Integrable (fun x => H x i * fderiv ℝ φ x (e i)) :=
      rb_integrable_of_tsupport hφc (((hHi i).mono hφO).mul (hφ1 _).continuousOn)
        fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx]
    have hw := hweak φ hφ hφc hφO
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [fderiv_of_notMem_tsupport ℝ fun h' => hx (hφO h')]] at hw
    simp_rw [rb_toLp_eq_sum, map_sum, map_smul, smul_eq_mul, Fin.sum_univ_two] at hw
    rw [integral_add (hint 0) (hint 1), hibp φ hφ hφc hφO 1] at hw
    linarith
  -- the weak gradient
  have hweakD : TauCeti.HasWeakFDerivOn volume Ω (fun y => H y 0)
      (fun x => rbLin ![-(L x 1), L x 0]) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, (hHi 0).locallyIntegrableOn hO.measurableSet,
      ((rbLin.continuous.comp_continuousOn (continuousOn_pi.2 fun j => by
        fin_cases j
        · exact (hLi 1).neg
        · exact hLi 0)).clm_apply continuousOn_const).locallyIntegrableOn hO.measurableSet,
      fun φ => ?_⟩
    have hφ := φ.contDiff
    have hφc := φ.hasCompactSupport
    have hφO : tsupport (φ : ChartPlane → ℝ) ⊆ O := φ.tsupport_subset
    have hφ1 : ∀ w, Continuous fun x => fderiv ℝ (φ : ChartPlane → ℝ) x w := fun w =>
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hint (i : Fin 2) : Integrable
        (fun x => H x 0 * fderiv ℝ (φ : ChartPlane → ℝ) x (e i)) :=
      rb_integrable_of_tsupport hφc (((hHi 0).mono hφO).mul (hφ1 _).continuousOn)
        fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx]
    have hintL (i : Fin 2) : Integrable (fun x => L x i * (φ : ChartPlane → ℝ) x) :=
      rb_integrable_of_tsupport hφc (((hLi i).mono hφO).mul hφ.continuous.continuousOn)
        fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
    have hl : ∀ x, lineDeriv ℝ (φ : ChartPlane → ℝ) x v • H x 0 =
        v 0 * (H x 0 * fderiv ℝ (φ : ChartPlane → ℝ) x (e 0)) +
          v 1 * (H x 0 * fderiv ℝ (φ : ChartPlane → ℝ) x (e 1)) := fun x => by
      rw [((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv, rb_fderiv_apply_eq_sum,
        smul_eq_mul]
      ring
    have hr : ∀ x, (φ : ChartPlane → ℝ) x • rbLin ![-(L x 1), L x 0] v =
        -(v 0 * (L x 1 * (φ : ChartPlane → ℝ) x)) + v 1 * (L x 0 * (φ : ChartPlane → ℝ) x) :=
      fun x => by
        rw [rbLin_apply, smul_eq_mul]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
    simp_rw [hl, hr]
    have e1 : ∫ x, (v 0 * (H x 0 * fderiv ℝ (φ : ChartPlane → ℝ) x (e 0)) +
        v 1 * (H x 0 * fderiv ℝ (φ : ChartPlane → ℝ) x (e 1))) =
        v 0 * (∫ x, H x 0 * fderiv ℝ (φ : ChartPlane → ℝ) x (e 0)) +
          v 1 * (∫ x, H x 0 * fderiv ℝ (φ : ChartPlane → ℝ) x (e 1)) := by
      rw [integral_add ((hint 0).const_mul _) ((hint 1).const_mul _), integral_const_mul,
        integral_const_mul]
    have e2 : ∫ x, (-(v 0 * (L x 1 * (φ : ChartPlane → ℝ) x)) +
        v 1 * (L x 0 * (φ : ChartPlane → ℝ) x)) =
        -(v 0 * (∫ x, L x 1 * (φ : ChartPlane → ℝ) x)) +
          v 1 * (∫ x, L x 0 * (φ : ChartPlane → ℝ) x) := by
      have hfun : (fun x => -(v 0 * (L x 1 * (φ : ChartPlane → ℝ) x)) +
          v 1 * (L x 0 * (φ : ChartPlane → ℝ) x)) =
          fun x => v 1 * (L x 0 * (φ : ChartPlane → ℝ) x) -
            v 0 * (L x 1 * (φ : ChartPlane → ℝ) x) := by
        funext x; ring
      rw [hfun, integral_sub ((hintL 0).const_mul _) ((hintL 1).const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    rw [e1, e2, hsplit _ hφ hφc hφO, hibp _ hφ hφc hφO 0]
    ring
  intro x hx
  exact hweakD.hasFDerivAt_of_continuousOn (hHi 0)
    (rbLin.continuous.comp_continuousOn (continuousOn_pi.2 fun j => by
      fin_cases j
      · exact (hLi 1).neg
      · exact hLi 0)) hx

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_flux_normal_hasFDerivAt
