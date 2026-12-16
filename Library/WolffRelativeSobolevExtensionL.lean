import WolffRelativeSobolevExtension
import WolffUniformSobolevLift
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

noncomputable section

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extend the range of a localized Sobolev map across an artificial
chart edge. The value is the actual zero extension and the derivative
energy is contractive at every semiclassical scale. -/
theorem exists_Wkp_relative_zeroExtensionL {V U : Opens E} (hVU : V ≤ U)
    {K : Set E} (hK : IsClosed K) (hKV : (U : Set E) ∩ K ⊆ V)
    (k : ℕ) (A : F →L[ℝ] AffineSobolevSpace V k)
    (hs : ∀ f, ∀ᵐ x ∂((volume : Measure E).restrict V), x ∉ K → Wkp.value k (A f) x = 0) :
    ∃ Z : F →L[ℝ] AffineSobolevSpace U k,
      (∀ f, (Wkp.value k (Z f) : E → ℝ) =ᵐ[(volume : Measure E).restrict U]
        (V : Set E).indicator (Wkp.value k (A f) : E → ℝ)) ∧
      ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → ∀ f,
        semiclassicalWkpNormSq h k (Z f) ≤ semiclassicalWkpNormSq h k (A f) := by
  let μ : Measure E := volume
  let Z₀ := extendByZeroLpₗᵢ (p := (2 : ℝ≥0∞)) (F := ℝ) ℝ μ V.isOpen.measurableSet.nullMeasurableSet hVU
  let T : F →L[ℝ] Lp ℝ 2 (μ.restrict U) :=
    Z₀.toContinuousLinearMap.comp ((Wkp.valueL k).comp A)
  let S (h : ℝ) (f : F) := semiclassicalWkpNormSq h k (A f)
  have hT (f : F) : (T f : E → ℝ) =ᵐ[μ.restrict U]
      (V : Set E).indicator (Wkp.value k (A f) : E → ℝ) :=
    coeFn_extendByZeroLpₗᵢ ℝ V.isOpen.measurableSet.nullMeasurableSet hVU (Wkp.value k (A f))
  have hOne (f : F) : S 1 f ≤ (‖A‖ * ‖f‖) ^ 2 := by
    change semiclassicalWkpNormSq 1 k (A f) ≤ _
    rw [semiclassicalWkpNormSq_one]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (A.le_opNorm f)
  have hLocal (h : ℝ) (_hh : 0 ≤ h) (_h₁ : h ≤ 1) (f : F) :
      ∃ u : AffineSobolevSpace U k, Wkp.value k u = T f ∧ semiclassicalWkpNormSq h k u ≤ S h f := by
    obtain ⟨u, hu, huN⟩ := exists_Wkp_relative_zeroExtension hVU hK hKV h k (A f) (hs f)
    exact ⟨u, Lp.ext (hu.trans (hT f).symm), huN⟩
  have hLift := exists_uniform_wkp_lift_of_estimates U k T S (norm_nonneg A) hOne hLocal
  refine Exists.elim hLift (fun Z hZ => ?_)
  refine ⟨Z, fun f => ?_, hZ.2⟩
  rw [hZ.1 f]
  exact hT f

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_Wkp_relative_zeroExtensionL
