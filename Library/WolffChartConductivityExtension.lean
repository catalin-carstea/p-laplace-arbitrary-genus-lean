import WolffDevelopedActualProfile
import WolffSmoothChartExtension

noncomputable section

open Function Filter Set
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The chart cutoff extends the logarithm of the true positive
conductivity. The extended conductivity and every derivative read
retain the original germs at the protected points. -/
theorem exists_positive_chartConductivity_of_log
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (γ : E → ℝ) (hγ : ContDiffOn ℝ ∞ γ U) (hpos : ∀ x ∈ U, 0 < γ x) :
    ∃ (L Γ : E → ℝ),
      ContDiff ℝ ∞ L ∧ ContDiff ℝ ∞ Γ ∧ HasCompactSupport L ∧
      (∀ x, Γ x = Real.exp (L x)) ∧
      ContDiff ℝ ∞ (wolffDevelopedLogConductivity Γ) ∧
      (∀ x ∈ K, L =ᶠ[𝓝 x] Real.log ∘ γ ∧ Γ =ᶠ[𝓝 x] γ ∧
        wolffDevelopedLogConductivity Γ x = wolffDevelopedLogConductivity γ x) := by
  have hlog : ContDiffOn ℝ ∞ (Real.log ∘ γ) U := by
    intro x hx
    exact ((Real.contDiffAt_log.mpr (hpos x hx).ne').comp_contDiffWithinAt x (hγ x hx))
  obtain ⟨L,hL,hLs,_,hNear⟩ := exists_contDiff_compactSupport_eq_near_compact hK hU hKU hlog
  let Γ := Real.exp ∘ L
  have hLogΓ : Real.log ∘ Γ = L := by
    funext x
    exact Real.log_exp _
  have hDiff : ContDiff ℝ ∞ (wolffDevelopedLogConductivity Γ) := by
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ ∞ (fun x => fderiv ℝ (Real.log ∘ Γ) x (chartAxis i))
    rw [hLogΓ]
    exact (ContinuousLinearMap.apply ℝ ℝ (chartAxis i)).contDiff.comp
      (hL.fderiv_right (m := ∞) (by simp))
  refine ⟨L,Γ,hL,Real.contDiff_exp.comp hL,hLs,fun _ => rfl,hDiff,?_⟩
  intro x hx
  have he := hNear x hx
  refine ⟨he,?_,?_⟩
  · filter_upwards [he,hU.mem_nhds (hKU hx)] with y hy hyU
    change Real.exp (L y) = γ y
    rw [hy,comp_apply,Real.exp_log (hpos y hyU)]
  · funext i
    change fderiv ℝ (Real.log ∘ Γ) x (chartAxis i) =
      fderiv ℝ (Real.log ∘ γ) x (chartAxis i)
    rw [hLogΓ,he.fderiv_eq]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_positive_chartConductivity_of_log
