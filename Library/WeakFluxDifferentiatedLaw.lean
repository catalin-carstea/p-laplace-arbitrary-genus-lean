import WeakChartDivergenceCurl
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

open Filter Set Function MeasureTheory TopologicalSpace TauCeti LineDeriv
open scoped InnerProductSpace Distributions ContDiff

noncomputable section

namespace PLaplaceGenus

set_option maxHeartbeats 6000000 in
/-- Differentiating a genuinely weakly differentiable divergence-free
current in a constant direction preserves its tested law. Only the
first weak derivative is required. -/
theorem integral_weakFlux_derivative_test_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {J : E → E} {DJ : E → E →L[ℝ] E} (hJ : HasWeakFDerivOn μ Ω J DJ)
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x (J x) ∂μ = 0)
    (v : E) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x (DJ x v) ∂μ = 0 := by
  classical
  let φv : 𝓓(Ω, ℝ) := ∂_{v} φ
  let φi := fun i : ι => (∂_{e i} φ : 𝓓(Ω, ℝ))
  let ji := fun i : ι => fun x => ⟪e i, J x⟫_ℝ
  let di := fun i : ι => fun x => ⟪e i, DJ x v⟫_ℝ
  have hd (i : ι) : HasWeakLineDerivOn μ Ω (ji i) (di i) v :=
    (hJ.hasWeakLineDerivOn v).clm_comp (innerSL ℝ (e i))
  have hRead (ψ : 𝓓(Ω, ℝ)) (x : E) (w : E) :
      fderiv ℝ (ψ : E → ℝ) x w = ∑ i, (∂_{e i} ψ : 𝓓(Ω, ℝ)) x • ⟪e i, w⟫_ℝ := by
    have hb : w = ∑ i, ⟪e i, w⟫_ℝ • e i := by
      conv_lhs => rw [← e.sum_repr w]
      simp only [e.repr_apply_apply]
    calc
      _ = fderiv ℝ (ψ : E → ℝ) x (∑ i, ⟪e i, w⟫_ℝ • e i) := congrArg _ hb
      _ = _ := by
        simp only [map_sum, map_smul, TestFunction.lineDerivOp_apply,
          ((ψ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i hi
        exact mul_comm _ _
  have hIBP (i : ι) : (∫ x, φi i x • di i x ∂μ) =
      -(∫ x, (∂_{e i} φv : 𝓓(Ω, ℝ)) x • ji i x ∂μ) := by
    have h := (hd i).integral_lineDeriv_smul_eq_neg_integral_smul (φi i)
    have hComm (x : E) : lineDeriv ℝ (φi i : E → ℝ) x v = (∂_{e i} φv : 𝓓(Ω, ℝ)) x := by
      rw [TestFunction.lineDerivOp_apply]
      exact TestFunction.lineDeriv_lineDerivOp_comm φ (e i) v x
    simp_rw [hComm] at h
    have hh := congrArg (fun t : ℝ => -t) h
    simpa only [neg_neg] using hh.symm
  have hQ (g : E → E) (ψ : 𝓓(Ω, ℝ)) : (∫ x in (Ω : Set E), fderiv ℝ (ψ : E → ℝ) x (g x) ∂μ) =
      ∫ x, fderiv ℝ (ψ : E → ℝ) x (g x) ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (ψ.tsupport_subset hh)), zero_apply]
  have h₀ := hweak φv
  rw [hQ] at h₀ ⊢
  simp_rw [hRead φv] at h₀
  simp_rw [hRead φ]
  change (∫ x, ∑ i, φi i x • di i x ∂μ) = 0
  rw [integral_finsetSum _ (fun i _ => (φi i).integrable_smul (hd i).locallyIntegrableOn_deriv)]
  have heq : (∑ i, ∫ x, φi i x • di i x ∂μ) =
      -(∑ i, ∫ x, (∂_{e i} φv : 𝓓(Ω, ℝ)) x • ji i x ∂μ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => hIBP i)
  rw [heq, neg_eq_zero]
  rw [← integral_finsetSum _ (fun i _ =>
    (∂_{e i} φv : 𝓓(Ω, ℝ)).integrable_smul (hd i).locallyIntegrableOn)]
  exact h₀

end PLaplaceGenus

#print axioms PLaplaceGenus.integral_weakFlux_derivative_test_eq_zero
