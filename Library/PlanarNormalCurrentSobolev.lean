import PlanarWeakNormalCurrent
import TauCeti.Analysis.Sobolev.W1p.Basic

open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace Distributions

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private def readAxis (i : Fin 2) : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

set_option maxHeartbeats 3100000 in
/-- In the planar weak divergence equation, L² tangential differentiability
of the current gives a full first Sobolev jet for the normal current.
The equality is for the original weak current on the patch. -/
theorem exists_W12_normal_current_of_tangential
    {Ω : Opens E} {J T : E → E}
    (hJ : MemLp J 2 ((Vol).restrict (Ω : Set E)))
    (hT : MemLp T 2 ((Vol).restrict (Ω : Set E)))
    (hTan : HasWeakLineDerivOn Vol Ω J T (e 1))
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x (J x) = 0) :
    ∃ q : W1p Vol Ω 2, (W1p.value q : E → ℝ) =ᵐ[(Vol).restrict (Ω : Set E)] fun x => J x 0 := by
  let J₀ := fun x => J x 0
  let J₁ := fun x => J x 1
  let T₀ := fun x => T x 0
  let T₁ := fun x => T x 1
  have hJp (i : Fin 2) : MemLp (fun x => J x i) 2 ((Vol).restrict (Ω : Set E)) :=
    (readAxis i).comp_memLp' hJ
  have hTp (i : Fin 2) : MemLp (fun x => T x i) 2 ((Vol).restrict (Ω : Set E)) :=
    (readAxis i).comp_memLp' hT
  have hloc (i : Fin 2) : LocallyIntegrableOn (fun x => J x i) Ω Vol :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hJp i).locallyIntegrable (by norm_num))
  have hTan₀ : HasWeakLineDerivOn Vol Ω J₀ T₀ (e 1) := hTan.clm_comp (readAxis 0)
  have hTan₁ : HasWeakLineDerivOn Vol Ω J₁ T₁ (e 1) := hTan.clm_comp (readAxis 1)
  have hsplit (φ : 𝓓(Ω, ℝ)) :
      (∫ x, lineDeriv ℝ (φ : E → ℝ) x (e 0) • J₀ x) +
        (∫ x, lineDeriv ℝ (φ : E → ℝ) x (e 1) • J₁ x) = 0 := by
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (e 0),
      ← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (e 1),
      ← integral_add (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc 0) φ (e 0)).restrict
        (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc 1) φ (e 1)).restrict]
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (hweak φ)
    have h := congrArg (fderiv ℝ (φ : E → ℝ) x) (e.sum_repr (J x))
    rw [Fin.sum_univ_two] at h
    simp only [EuclideanSpace.basisFun_repr, map_add, map_smul] at h
    rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    simpa only [J₀, J₁, smul_eq_mul, mul_comm] using h
  have hN := planar_hasWeakNormalCurrentDeriv (hloc 0) hTan₁ hsplit
  let D := fun x => -T₁ x • innerSL ℝ (e 0) + T₀ x • innerSL ℝ (e 1)
  have hD : HasWeakFDerivOn Vol Ω J₀ D := by
    apply e.toBasis.hasWeakFDerivOn_of_forall (hloc 0)
    intro i
    fin_cases i
    · have hRead : (fun x => D x (e 0)) = -T₁ := by
        funext x
        change -T₁ x * inner ℝ (e 0) (e 0) + T₀ x * inner ℝ (e 1) (e 0) = -T₁ x
        rw [e.inner_eq_ite, e.inner_eq_ite]
        norm_num
      change HasWeakLineDerivOn Vol Ω J₀ (fun x => D x (e 0)) (e 0)
      rw [hRead]
      exact hN
    · have hRead : (fun x => D x (e 1)) = T₀ := by
        funext x
        change -T₁ x * inner ℝ (e 0) (e 1) + T₀ x * inner ℝ (e 1) (e 1) = T₀ x
        rw [e.inner_eq_ite, e.inner_eq_ite]
        norm_num
      change HasWeakLineDerivOn Vol Ω J₀ (fun x => D x (e 1)) (e 1)
      rw [hRead]
      exact hTan₀
  have hD₂ : MemLp D 2 ((Vol).restrict (Ω : Set E)) :=
    ((ContinuousLinearMap.toSpanSingleton ℝ (innerSL ℝ (e 0))).comp_memLp' (hTp 1).neg).add
      ((ContinuousLinearMap.toSpanSingleton ℝ (innerSL ℝ (e 1))).comp_memLp' (hTp 0))
  obtain ⟨w, hw, _⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn (hJp 0) hD₂ hD
  exact ⟨w, hw⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_W12_normal_current_of_tangential
