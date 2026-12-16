import WolffWeakMixedEquation
import Proof.WolffMollificationDerivatives

noncomputable section

open MeasureTheory Matrix Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {ι : Type*} [Fintype ι]

/-- In Euclidean coordinates the trace of a derivative is the sum of
the directional derivatives of the coordinate functions. -/
theorem trace_fderiv_eq_sum_scalarPartial {V : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι} (hV : DifferentiableAt ℝ V x) :
    LinearMap.trace ℝ (EuclideanSpace ℝ ι) (fderiv ℝ V x).toLinearMap =
      ∑ i, scalarPartial (EuclideanSpace.basisFun ι ℝ i) (fun y => V y i) x := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let P := EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i
  have h := P.hasFDerivAt.comp x hV.hasFDerivAt
  change ⟪EuclideanSpace.basisFun ι ℝ i, fderiv ℝ V x (EuclideanSpace.basisFun ι ℝ i)⟫_ℝ =
    fderiv ℝ (P ∘ V) x (EuclideanSpace.basisFun ι ℝ i)
  rw [h.fderiv, ContinuousLinearMap.comp_apply, real_inner_comm, EuclideanSpace.inner_basisFun_real]
  rfl

variable [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}

/-- A smooth physical flux equation gives the mixed equation against
all zero-trace tests, for the canonical Sobolev representative. -/
theorem energyFormH1_eq_mixed_of_classical
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (μ.restrict Ω))
    (u : W1p μ Ω 2) {w f : EuclideanSpace ℝ ι → ℝ}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : W1p.gradient u =ᵐ[μ.restrict Ω] ∇ w)
    (hf : MemLp f 2 (μ.restrict Ω)) (hG : MemLp G 2 (μ.restrict Ω))
    (hFlux : ContDiff ℝ 1 (fun x => toEuclideanCLM (n := ι) (𝕜 := ℝ) (a x) (∇ w x) + G x))
    (hDiv : ∀ x ∈ Ω, (∑ i, scalarPartial (EuclideanSpace.basisFun ι ℝ i)
      (fun y => (toEuclideanCLM (n := ι) (𝕜 := ℝ) (a y) (∇ w y) + G y) i) x) = -f x)
    (v : W1p0 μ Ω 2) :
    energyFormH1 a 0 0 u v.val =
      (∫ x in Ω, f x * W1p.value v.val x ∂μ) -
        ∫ x in Ω, ⟪G x, W1p.gradient v.val x⟫_ℝ ∂μ := by
  refine energyFormH1_eq_mixed_of_test hcoeff u hf hG (fun φ => ?_) v
  let Z (x : EuclideanSpace ℝ ι) := toEuclideanCLM (n := ι) (𝕜 := ℝ) (a x) (∇ w x) + G x
  have hWeak : HasWeakFDerivOn μ Ω Z (fderiv ℝ Z) := hFlux.contDiffOn.hasWeakFDerivOn_fderiv
  have hGreen := hWeak.integral_inner_gradient_eq_neg_integral_smul_trace φ
  have hGrad0 (x : EuclideanSpace ℝ ι) (hx : x ∉ (Ω : Set _)) :
      ∇ (φ : EuclideanSpace ℝ ι → ℝ) x = 0 := by
    simp [gradient, fderiv_of_notMem_tsupport ℝ (fun h => hx (φ.tsupport_subset h))]
  have hGreen' : (∫ x in Ω, ⟪∇ (φ : EuclideanSpace ℝ ι → ℝ) x, Z x⟫_ℝ ∂μ) =
      ∫ x in Ω, f x * φ x ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hGrad0 x hx, inner_zero_left]),
      hGreen, ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [φ.zero_on_compl hx]),
      ← integral_neg]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx => ?_
    rw [trace_fderiv_eq_sum_scalarPartial (hFlux.differentiable one_ne_zero x), hDiv x hx, smul_eq_mul]
    ring
  let q := W1p.ofTestFunctionₗ μ Ω 2 φ
  have hP := gradientTestFunctionLp_apply_ae (mu := μ) 2 φ
  have hI : Integrable (fun x => matrixBilinearForm (a x) (W1p.gradient q x) (W1p.gradient u x))
      (μ.restrict Ω) := by
    -- This follows from the bounded energy integrand.
    have hc := integrable_energyIntegrand_jetField hcoeff u q
    simpa [jetField_apply, energyIntegrand_apply, driftForm_apply, massForm_apply] using hc
  have hJ : Integrable (fun x => ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ) (μ.restrict Ω) := by
    refine (hG.integrable_inner (Lp.memLp (W1p.gradient q))).congr ?_
    filter_upwards [hP] with x hx
    exact congrArg (fun y => ⟪G x, y⟫_ℝ) (by simpa only [q, W1p.gradient_ofTestFunctionₗ] using hx)
  have hSplit : (∫ x in Ω, ⟪∇ (φ : EuclideanSpace ℝ ι → ℝ) x, Z x⟫_ℝ ∂μ) =
      energyFormH1 a 0 0 u q + ∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂μ := by
    rw [energyFormH1_zero_zero_eq_setIntegral, ← integral_add hI hJ]
    refine integral_congr_ae ?_
    filter_upwards [hu, hP] with x hx hx'
    have hq : W1p.gradient q x = ∇ (φ : EuclideanSpace ℝ ι → ℝ) x := by
      simpa only [q, W1p.gradient_ofTestFunctionₗ] using hx'
    dsimp only [Z, Pi.add_apply]
    rw [hx, hq, inner_add_right, inner_toEuclideanCLM, matrixBilinearForm_apply,
      real_inner_comm (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)]
  exact eq_sub_of_add_eq (hSplit.symm.trans hGreen')

#print axioms trace_fderiv_eq_sum_scalarPartial
#print axioms energyFormH1_eq_mixed_of_classical

end PLaplaceGenus.Wolff
