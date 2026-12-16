import WeakChartBeltrami
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import Mathlib.MeasureTheory.SpecificCodomains.Pi

open Set Filter Function MeasureTheory TopologicalSpace TauCeti Complex
open scoped NNReal ENNReal ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

/-- The ordered chart coordinates are the real and imaginary parts,
in this order, of the complex coordinate. -/
def chartComplexIso : E ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

def chartComplexOpens (Ω : Opens E) : Opens ℂ :=
  ⟨chartComplexIso.symm ⁻¹' (Ω : Set E), Ω.isOpen.preimage chartComplexIso.symm.continuous⟩

theorem measurePreserving_chartComplexIso_symm (Ω : Opens E) :
    MeasurePreserving chartComplexIso.symm
      ((volume : Measure ℂ).restrict (chartComplexOpens Ω : Set ℂ))
      ((volume : Measure E).restrict (Ω : Set E)) :=
  chartComplexIso.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet

private theorem chartComplexIso_symm_one : chartComplexIso.symm (1 : ℂ) = e 0 := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> simp [chartComplexIso, Complex.orthonormalBasisOneI_repr_apply,
    EuclideanSpace.basisFun_apply]

private theorem chartComplexIso_symm_I : chartComplexIso.symm Complex.I = e 1 := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> simp [chartComplexIso, Complex.orthonormalBasisOneI_repr_apply,
    EuclideanSpace.basisFun_apply]

private theorem wirtingerPartsCLM_eq_of_apply_basis (D : ℂ →L[ℝ] ℂ) :
    wirtingerPartsCLM ((D 1 - Complex.I * D Complex.I) / 2)
      ((D 1 + Complex.I * D Complex.I) / 2) = D := by
  apply DFunLike.coe_injective
  apply congrArg (fun L : ℂ →ₗ[ℝ] ℂ => (L : ℂ → ℂ))
  apply Complex.basisOneI.ext
  intro i
  fin_cases i
  · simp only [Complex.coe_basisOneI]
    change wirtingerPartsCLM _ _ (1 : ℂ) = D 1
    simp only [wirtingerPartsCLM_apply, map_one, one_smul]
    ring
  · simp only [Complex.coe_basisOneI]
    change wirtingerPartsCLM _ _ Complex.I = D Complex.I
    simp only [wirtingerPartsCLM_apply, Complex.conj_I, smul_eq_mul]
    rw [show Complex.I * ((D 1 - Complex.I * D Complex.I) / 2) +
      -Complex.I * ((D 1 + Complex.I * D Complex.I) / 2) =
        -Complex.I ^ 2 * D Complex.I by ring]
    rw [Complex.I_sq, neg_neg, one_mul]

private def complexGradientPairCLM {Ω : Opens E} (u v : ChartW12 Ω) (x : E) : E →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((innerSL ℝ (W1p.gradient u x)).prod (innerSL ℝ (W1p.gradient v x)))

private theorem complexGradientPairCLM_apply {Ω : Opens E} (u v : ChartW12 Ω)
    (x : E) (i : Fin 2) : complexGradientPairCLM u v x (e i) = weakChartComplexPartial u v i x := by
  apply Complex.ext <;> simp [complexGradientPairCLM, weakChartComplexPartial]

/-- The planar W¹² pair supplies the actual weak derivative in the
complex chart. Its Wirtinger parts have the same orientation and
sign as the actual real-coordinate readouts. -/
theorem hasWeakFDerivOn_weakChartComplexField_comp_chartComplexIso
    {Ω : Opens E} (u v : ChartW12 Ω) :
    HasWeakFDerivOn (volume : Measure ℂ) (chartComplexOpens Ω)
      (weakChartComplexField u v ∘ chartComplexIso.symm)
      (fun z => wirtingerPartsCLM (weakChartWirtingerZ u v (chartComplexIso.symm z))
        (weakChartWirtingerBarZ u v (chartComplexIso.symm z))) := by
  have h := ((W1p.hasWeakFDerivOn u).prodMk (W1p.hasWeakFDerivOn v)).clm_comp
    Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have h₀ : HasWeakFDerivOn (volume : Measure E) Ω (weakChartComplexField u v)
      (complexGradientPairCLM u v) := by
    have hEq : (fun x => Complex.equivRealProdCLM.symm.toContinuousLinearMap
        (W1p.value u x, W1p.value v x)) = weakChartComplexField u v := by
      funext x
      apply Complex.ext <;> simp [weakChartComplexField]
    exact hEq ▸ h
  let T := chartComplexIso.symm.toContinuousLinearEquiv
  have hT : MeasurePreserving T (volume : Measure ℂ) (volume : Measure E) :=
    chartComplexIso.symm.measurePreserving
  have h₁ := h₀.comp_continuousLinearEquiv (U := chartComplexOpens Ω) T hT (fun _ hz => hz)
  refine h₁.congr_ae_deriv (Eventually.of_forall fun z => ?_)
  let L := (complexGradientPairCLM u v (chartComplexIso.symm z)).comp (T : ℂ →L[ℝ] E)
  have hL0 : L 1 = weakChartComplexPartial u v 0 (chartComplexIso.symm z) := by
    change complexGradientPairCLM u v (chartComplexIso.symm z) (chartComplexIso.symm 1) = _
    rw [chartComplexIso_symm_one, complexGradientPairCLM_apply]
  have hL1 : L Complex.I = weakChartComplexPartial u v 1 (chartComplexIso.symm z) := by
    change complexGradientPairCLM u v (chartComplexIso.symm z) (chartComplexIso.symm Complex.I) = _
    rw [chartComplexIso_symm_I, complexGradientPairCLM_apply]
  have h := wirtingerPartsCLM_eq_of_apply_basis L
  rw [hL0, hL1] at h
  exact h.symm

private theorem memLp_weakChartComplexPartial {Ω : Opens E} (u v : ChartW12 Ω) (i : Fin 2) :
    MemLp (weakChartComplexPartial u v i) 2 ((volume : Measure E).restrict (Ω : Set E)) := by
  let ev : E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (e i)).comp (innerSL ℝ)
  have h_u := ev.comp_memLp' (Lp.memLp (W1p.gradient u))
  have h_v := ev.comp_memLp' (Lp.memLp (W1p.gradient v))
  have h : MemLp (fun x => (ev (W1p.gradient u x), ev (W1p.gradient v x))) 2
      ((volume : Measure E).restrict (Ω : Set E)) := MemLp.of_fst_snd ⟨h_u, h_v⟩
  have hc := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp_memLp' h
  exact hc.ae_eq (Eventually.of_forall fun x => by
    apply Complex.ext <;> simp [ev, weakChartComplexPartial])

theorem memLp_transported_weakChartWirtinger {Ω : Opens E} (u v : ChartW12 Ω) :
    MemLp (weakChartWirtingerZ u v ∘ chartComplexIso.symm) 2
        ((volume : Measure ℂ).restrict (chartComplexOpens Ω : Set ℂ)) ∧
      MemLp (weakChartWirtingerBarZ u v ∘ chartComplexIso.symm) 2
        ((volume : Measure ℂ).restrict (chartComplexOpens Ω : Set ℂ)) := by
  have h₀ := memLp_weakChartComplexPartial u v 0
  have h₁ := (memLp_weakChartComplexPartial u v 1).const_mul Complex.I
  have hZ : MemLp (weakChartWirtingerZ u v) 2 ((volume : Measure E).restrict (Ω : Set E)) := by
    unfold weakChartWirtingerZ
    simp_rw [div_eq_mul_inv]
    exact (h₀.sub h₁).mul_const (2 : ℂ)⁻¹
  have hB : MemLp (weakChartWirtingerBarZ u v) 2 ((volume : Measure E).restrict (Ω : Set E)) := by
    unfold weakChartWirtingerBarZ
    simp_rw [div_eq_mul_inv]
    exact (h₀.add h₁).mul_const (2 : ℂ)⁻¹
  exact ⟨hZ.comp_measurePreserving (measurePreserving_chartComplexIso_symm Ω),
    hB.comp_measurePreserving (measurePreserving_chartComplexIso_symm Ω)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.hasWeakFDerivOn_weakChartComplexField_comp_chartComplexIso

#print axioms PLaplaceGenus.memLp_transported_weakChartWirtinger
