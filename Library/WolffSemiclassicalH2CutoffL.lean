import WolffSemiclassicalH2Cutoff
import WolffUniformSobolevLift

noncomputable section

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Multiplication by a fixed cutoff on the order-two graph, uniformly
bounded in the semiclassical norms down to scale zero. -/
theorem exists_Wkp_cutoffL_semiclassicalH2
    {Ω : Opens E} {a : E → ℝ} (ha : ContDiff ℝ ∞ a) {M : ℝ} (hM : 0 ≤ M)
    (haM : ∀ x ∈ Ω, |a x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ a x‖ ≤ M)
    (hsecond : ∀ i x, x ∈ Ω → ‖∇ (fun y => fderiv ℝ a y (e i)) x‖ ≤ M) :
    ∃ L : AffineSobolevSpace Ω 2 →L[ℝ] AffineSobolevSpace Ω 2,
      (∀ v, Wkp.value 2 (L v) =ᵐ[(volume : Measure E).restrict Ω]
        fun x => a x * Wkp.value 2 v x) ∧
      ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → ∀ v,
        semiclassicalWkpNormSq h 2 (L v) ≤ 112 * M ^ 2 * semiclassicalWkpNormSq h 2 v := by
  let μ : Measure E := volume
  let A : W1p μ Ω 2 →L[ℝ] W1p μ Ω 2 := W1p.contDiffSMulL a ha hM haM hgradM
  let T : AffineSobolevSpace Ω 2 →L[ℝ] Lp ℝ 2 (μ.restrict Ω) :=
    (Wkp.valueL 1).comp (A.comp (Wkp.lowerOrderL 1))
  let C := Real.sqrt (112 * M ^ 2)
  let S (h : ℝ) (v : AffineSobolevSpace Ω 2) :=
    112 * M ^ 2 * semiclassicalWkpNormSq h 2 v
  have hT (v : AffineSobolevSpace Ω 2) :
      (T v : E → ℝ) =ᵐ[μ.restrict Ω] fun x => a x * Wkp.value 2 v x := by
    change (Wkp.value 1 (W1p.contDiffSMul a ha hM haM hgradM (Wkp.lowerOrder 1 v)) : E → ℝ)
      =ᵐ[μ.restrict Ω] fun x => a x * Wkp.value 2 v x
    rw [Wkp.value_one, Wkp.value_succ, Wkp.value_one]
    exact W1p.value_contDiffSMul_ae ha hM haM hgradM (Wkp.lowerOrder 1 v)
  have hOne (v : AffineSobolevSpace Ω 2) : S 1 v ≤ (C * ‖v‖) ^ 2 := by
    change 112 * M ^ 2 * semiclassicalWkpNormSq 1 2 v ≤ _
    rw [semiclassicalWkpNormSq_one, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 112 * M ^ 2)]
  have hLocal (h : ℝ) (hh : 0 ≤ h) (h₁ : h ≤ 1) (v : AffineSobolevSpace Ω 2) :
      ∃ u : AffineSobolevSpace Ω 2, Wkp.value 2 u = T v ∧ semiclassicalWkpNormSq h 2 u ≤ S h v := by
    obtain ⟨u, hu, huN⟩ := exists_Wkp_cutoff_semiclassicalH2 ha hM haM hgradM hsecond hh h₁ v
    exact ⟨u, Lp.ext (hu.trans (hT v).symm), huN⟩
  have hLift := exists_uniform_wkp_lift_of_estimates Ω 2 T S (Real.sqrt_nonneg _) hOne hLocal
  refine Exists.elim hLift (fun L hL => ?_)
  refine ⟨L, fun v => ?_, hL.2⟩
  rw [hL.1 v]
  exact hT v

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_Wkp_cutoffL_semiclassicalH2
