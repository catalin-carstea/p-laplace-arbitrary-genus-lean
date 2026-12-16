import WolffChartFrameOps
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey

noncomputable section
set_option maxHeartbeats 1100000

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped NNReal ENNReal ContDiff InnerProductSpace BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- An ambient reading of a continuous boundary function. Its open-set
derivative will only be used inside the domain. -/
def closedJetExtend {Ω : Opens E} (f : closure (Ω : Set E) → ℝ) (x : E) : ℝ := by
  classical
  exact if hx : x ∈ closure (Ω : Set E) then f ⟨x, hx⟩ else 0

theorem closedJetExtend_apply_of_mem {Ω : Opens E} (f : closure (Ω : Set E) → ℝ)
    (x : closure (Ω : Set E)) : closedJetExtend f x = f x := dite_eq_left x.property

private theorem continuousOn_closedJetExtend {Ω : Opens E} {f : closure (Ω : Set E) → ℝ}
    (hf : Continuous f) : ContinuousOn (closedJetExtend f) Ω := by
  rw [continuousOn_iff_continuous_domRestrict]
  let e (x : Ω) : closure (Ω : Set E) := ⟨x, subset_closure x.property⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  convert hf.comp he using 1
  funext x
  exact closedJetExtend_apply_of_mem f (e x)

/-- Continuous value and first coordinate derivatives on the closed
reference patch, with the actual weak readings and classical interior
derivative. -/
structure ClosedH4Jet (Ω : Opens E) (u : ChartH Ω 4) where
  value : closure (Ω : Set E) → ℝ
  axisDerivative : Fin 2 → closure (Ω : Set E) → ℝ
  continuous_value : Continuous value
  continuous_axisDerivative : ∀ j, Continuous (axisDerivative j)
  value_ae : (Wkp.value 4 u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] closedJetExtend value
  axisDerivative_ae : ∀ j, chartDirectionalRead 3 (chartAxis j) u
      =ᵐ[(volume : Measure E).restrict Ω] closedJetExtend (axisDerivative j)
  hasFDerivAt_value : ∀ x (hx : x ∈ Ω),
    HasFDerivAt (closedJetExtend value)
      (∑ j, axisDerivative j ⟨x, subset_closure hx⟩ • innerSL ℝ (chartAxis j)) x

theorem exists_closedH4Jet_of_morrey {Ω : Opens E} {α : ℝ≥0}
    (T : ChartH Ω 2 →L[ℝ] HolderSpace α (closure (Ω : Set E)) ℝ)
    (hT : ∀ u, ∀ᵐ x ∂(volume : Measure E), ∀ hx : x ∈ Ω,
      T u ⟨x, subset_closure hx⟩ = Wkp.value 2 u x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ChartH Ω 4, ∃ J : ClosedH4Jet Ω u,
      ∀ x, ‖J.value x‖ + ∑ j, ‖J.axisDerivative j x‖ ≤ C * ‖u‖ := by
  refine ⟨3 * ‖T‖, by positivity, ?_⟩
  intro u
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let w := Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u)
  let g (j : Fin 2) := Wkp.lowerOrder 2 (sobolevDirectionalL 3 (chartAxis j) u)
  let f : closure (Ω : Set E) → ℝ := T w
  let d (j : Fin 2) : closure (Ω : Set E) → ℝ := T (g j)
  have hf : Continuous f := (T w).toBoundedContinuousFunction.continuous
  have hd (j : Fin 2) : Continuous (d j) := (T (g j)).toBoundedContinuousFunction.continuous
  have hMorrey (k : ChartH Ω 2) :
      (Wkp.value 2 k : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
        closedJetExtend (fun x => T k x) := by
    filter_upwards [ae_restrict_of_ae (hT k), ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [closedJetExtend_apply_of_mem (fun x => T k x) ⟨x, subset_closure hxΩ⟩]
    exact (hx hxΩ).symm
  have hV : (Wkp.value 4 u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] closedJetExtend f := by
    rw [Wkp.value_succ 3 u, Wkp.value_succ 2 (Wkp.lowerOrder 3 u)]
    exact hMorrey w
  have hGrad (j : Fin 2) :
      (Wkp.value 3 (sobolevDirectionalL 3 (chartAxis j) u) : E → ℝ)
        =ᵐ[(volume : Measure E).restrict Ω] closedJetExtend (d j) := by
    rw [Wkp.value_succ 2 (sobolevDirectionalL 3 (chartAxis j) u)]
    exact hMorrey (g j)
  have hWeak (j : Fin 2) : HasWeakLineDerivOn (volume : Measure E) Ω
      (closedJetExtend f) (closedJetExtend (d j)) (chartAxis j) :=
    ((sobolevDirectionalL_weak 3 (chartAxis j) u).congr_ae hV).congr_ae_deriv (hGrad j)
  have hC : ContinuousOn (closedJetExtend f) Ω := continuousOn_closedJetExtend hf
  have hD (j : Fin 2) : ContinuousOn (closedJetExtend (d j)) Ω := continuousOn_closedJetExtend (hd j)
  obtain ⟨hDC, hDF⟩ := contDiffOn_sum_innerSL_and_hasWeakFDerivOn
    (b := b) (fun j => contDiffOn_zero.2 (hD j))
    (hWeak 0).locallyIntegrableOn (fun j => hWeak j)
  have hF (x : E) (hx : x ∈ Ω) :
    HasFDerivAt (closedJetExtend f)
      (∑ j, d j ⟨x, subset_closure hx⟩ • innerSL ℝ (chartAxis j)) x := by
    have h := hDF.hasFDerivAt_of_continuousOn hC hDC.continuousOn hx
    simpa only [chartAxis, b, closedJetExtend_apply_of_mem _ (⟨x, subset_closure hx⟩ : closure (Ω : Set E))]
      using h
  let J : ClosedH4Jet Ω u :=
    ⟨f, d, hf, hd, hV, fun j => (chartDirectionalL_value_ae 3 (chartAxis j) u).symm.trans (hGrad j), hF⟩
  refine ⟨J, ?_⟩
  intro x
  have hB (k : ChartH Ω 2) : ‖T k x‖ ≤ ‖T‖ * ‖k‖ :=
    ((T k).toBoundedContinuousFunction.norm_coe_le_norm x).trans
      ((HolderSpace.norm_toBoundedContinuousFunction_le _).trans (T.le_opNorm k))
  have hw : ‖w‖ ≤ ‖u‖ :=
    (Wkp.norm_lowerOrder_le 2 (Wkp.lowerOrder 3 u)).trans (Wkp.norm_lowerOrder_le 3 u)
  have hg (j : Fin 2) : ‖g j‖ ≤ ‖u‖ := by
    refine (Wkp.norm_lowerOrder_le 2 (sobolevDirectionalL 3 (chartAxis j) u)).trans ?_
    have haxis : ‖chartAxis j‖ = 1 := b.norm_eq_one j
    simpa only [haxis, one_mul] using sobolevDirectionalL_norm_le 3 (chartAxis j) u
  change ‖T w x‖ + ∑ j, ‖T (g j) x‖ ≤ _
  rw [Fin.sum_univ_two]
  linarith [(hB w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg T)),
    (hB (g 0)).trans (mul_le_mul_of_nonneg_left (hg 0) (norm_nonneg T)),
    (hB (g 1)).trans (mul_le_mul_of_nonneg_left (hg 1) (norm_nonneg T))]

#print axioms exists_closedH4Jet_of_morrey
end PLaplaceGenus.Wolff
