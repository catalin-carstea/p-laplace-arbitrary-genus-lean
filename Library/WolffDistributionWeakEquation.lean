import WolffMollifiedMixedFlux

noncomputable section

open ContinuousLinearMap MeasureTheory Matrix Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.basisFun ι ℝ

/-- Once an L² distributional solution has its H¹ witness, the same
tested equation is the weak energy equation on that chart. -/
theorem energyFormH1_eq_mixed_of_distribution
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω V : Opens E} (hV : V ≤ Ω)
    {a : E → Matrix ι ι ℝ} (ha : ∀ i j, ContDiff ℝ ∞ (fun x => a x i j))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (μ.restrict V))
    {u f : E → ℝ} {G : ι → E → ℝ} (w : W1p μ V 2)
    (hu : W1p.value w =ᵐ[μ.restrict V] u)
    (hf : MemLp f 2 (μ.restrict V)) (hG : MemLp (fluxOfComponents G) 2 (μ.restrict V))
    (hWeak : ∀ φ : 𝓓(Ω, ℝ),
      (∑ i, ∑ j, ∫ y, u y * scalarPartial (e j)
        (fun z => a z i j * scalarPartial (e i) (φ : E → ℝ) z) y ∂μ) =
        (∫ y, f y * φ y ∂μ) - ∑ i, ∫ y, G i y * scalarPartial (e i) (φ : E → ℝ) y ∂μ)
    (v : W1p0 μ V 2) :
    energyFormH1 a 0 0 w v.val =
      (∫ x in V, -f x * W1p.value v.val x ∂μ) -
        ∫ x in V, ⟪-fluxOfComponents G x, W1p.gradient v.val x⟫_ℝ ∂μ := by
  refine energyFormH1_eq_mixed_of_test hcoeff w hf.neg hG.neg (fun φ => ?_) v
  let φ' : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hV⟩
  have hD := hWeak φ'
  let P (i j : ι) : 𝓓(V, ℝ) :=
    ⟨fun z => a z i j * scalarPartial (e i) (φ : E → ℝ) z,
      (ha i j).mul ((φ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const),
      ((φ.hasCompactSupport.fderiv_apply ℝ (e i))).mul_left,
      tsupport_mul_subset_right.trans
        ((tsupport_fderiv_apply_subset ℝ (e i)).trans φ.tsupport_subset)⟩
  have hWeakGrad (j : ι) :=
    ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (e j)).congr_ae hu
  have hTest (i j : ι) :
      (∫ y, u y * scalarPartial (e j) (fun z => a z i j *
        scalarPartial (e i) (φ : E → ℝ) z) y ∂μ) =
      -(∫ y in V, a y i j * scalarPartial (e i) (φ : E → ℝ) y *
        W1p.gradient w y j ∂μ) := by
    have hp := (hWeakGrad j).integral_lineDeriv_smul_eq_neg_integral_smul (P i j)
    rw [← setIntegral_smul_eq_integral_smul (P i j)] at hp
    have hline (y : E) : lineDeriv ℝ (P i j : E → ℝ) y (e j) =
        scalarPartial (e j) (fun z => a z i j * scalarPartial (e i) (φ : E → ℝ) z) y :=
      ((P i j).contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
    simp only [hline, innerSL_apply_apply, EuclideanSpace.inner_basisFun_real, smul_eq_mul] at hp
    change (∫ x, scalarPartial (e j) (fun z => a z i j * scalarPartial (e i) (φ : E → ℝ) z) x *
      u x ∂μ) = _ at hp
    calc
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
      _ = _ := hp
  have hF : (∫ x, f x * φ' x ∂μ) = ∫ x in V, f x * φ x ∂μ := by
    change (∫ x, f x * φ x ∂μ) = _
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [φ.zero_on_compl hx]
      exact mul_zero _).symm
  have hOne : (∫ x in V, (-f x) * φ x ∂μ) = -∫ x in V, f x * φ x ∂μ := by
    simp_rw [neg_mul, integral_neg]
  have hPair (i : ι) :
      (∫ y, G i y * scalarPartial (e i) (φ' : E → ℝ) y ∂μ) =
      ∫ y in V, G i y * scalarPartial (e i) (φ : E → ℝ) y ∂μ := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [scalarPartial, fderiv_of_notMem_tsupport ℝ (fun hm => hx (φ.tsupport_subset hm)), zero_apply, mul_zero]
  have hE : energyFormH1 a 0 0 w (W1p.ofTestFunctionₗ μ V 2 φ) =
      ∑ i, ∑ j, ∫ x in V, a x i j * scalarPartial (e i) (φ : E → ℝ) x *
        W1p.gradient w x j ∂μ := by
    have hI (i j : ι) : Integrable (fun x => a x i j *
        scalarPartial (e i) (φ : E → ℝ) x * W1p.gradient w x j) (μ.restrict V) := by
      have := ((P i j).integrable_smul (hWeakGrad j).locallyIntegrableOn_deriv).mono_measure
        (Measure.restrict_le_self (s := (V : Set E)))
      exact this.congr (Filter.Eventually.of_forall fun x => by
        change _ • _ = _
        rw [innerSL_apply_apply, EuclideanSpace.inner_basisFun_real, smul_eq_mul]
        rfl)
    simp_rw [← integral_finsetSum _ fun j _ => hI _ j]
    rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j)),
      energyFormH1_zero_zero_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := μ) 2 φ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ]
    change matrixBilinearForm _ (gradientTestFunctionLp 2 φ x) _ = _
    rw [hx, matrixBilinearForm_apply]
    simp only [Matrix.mulVec, dotProduct, scalarPartial_eq_gradient_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hR : (∫ x in V, ⟪-fluxOfComponents G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) =
      -(∑ i, ∫ y in V, G i y * scalarPartial (e i) (φ : E → ℝ) y ∂μ) := by
    have hGlocal (i : ι) : LocallyIntegrableOn (G i) V μ := by
      have hQ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i).comp_memLp' hG
      have hQ' : MemLp (G i) 2 (μ.restrict V) := by
        exact hQ.ae_eq (Filter.Eventually.of_forall fun x => fluxOfComponents_apply G x i)
      exact locallyIntegrableOn_of_locallyIntegrable_restrict (hQ'.locallyIntegrable (by norm_num))
    have hI (i : ι) : Integrable (fun x => G i x * scalarPartial (e i) (φ : E → ℝ) x)
        (μ.restrict V) := by
      have := (integrable_lineDeriv_smul_of_locallyIntegrableOn (hGlocal i) φ (e i)).mono_measure
        (Measure.restrict_le_self (s := (V : Set E)))
      have hLine (x : E) : lineDeriv ℝ (φ : E → ℝ) x (e i) = scalarPartial (e i) φ x :=
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
      simpa only [hLine, smul_eq_mul, mul_comm] using this
    rw [← integral_finsetSum _ (fun i _ => hI i), ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [inner_neg_left, PiLp.inner_apply, scalarPartial_eq_gradient_apply]
    simp [fluxOfComponents_apply, mul_comm]
  change _ = (∫ x in V, (-f x) * φ x ∂μ) -
      ∫ x in V, ⟪-fluxOfComponents G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ
  change (∑ i, ∑ j, ∫ y, u y * scalarPartial (e j)
    (fun z => a z i j * scalarPartial (e i) (φ : E → ℝ) z) y ∂μ) =
    (∫ y, f y * φ' y ∂μ) - ∑ i, ∫ y, G i y * scalarPartial (e i) (φ' : E → ℝ) y ∂μ at hD
  simp_rw [hTest, Finset.sum_neg_distrib, hF, hPair] at hD
  rw [hE, hR, hOne]
  linarith

#print axioms energyFormH1_eq_mixed_of_distribution

end PLaplaceGenus.Wolff
