import WolffFiniteWkpCover
import WolffSemiclassicalWkpNormBounds

noncomputable section

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A Sobolev section supported away from the artificial edge of a chart
extends by zero across that edge. The closed support set may meet the
boundary of the target open set. -/
theorem exists_Wkp_relative_zeroExtension {V U : Opens E} (hVU : V ≤ U)
    {K : Set E} (hK : IsClosed K) (hKV : (U : Set E) ∩ K ⊆ V)
    (h : ℝ) (k : ℕ) (u : AffineSobolevSpace V k)
    (hs : ∀ᵐ x ∂((volume : Measure E).restrict V), x ∉ K → Wkp.value k u x = 0) :
    ∃ v : AffineSobolevSpace U k,
      (Wkp.value k v : E → ℝ) =ᵐ[(volume : Measure E).restrict U]
        (V : Set E).indicator (Wkp.value k u : E → ℝ) ∧
      semiclassicalWkpNormSq h k v ≤ semiclassicalWkpNormSq h k u := by
  classical
  let Z : Opens E := ⟨(U : Set E) \ K, U.isOpen.sdiff hK⟩
  let O : Bool → Opens E
    | false => V
    | true => Z
  have hO : (⨆ b, O b) = U := by
    apply Opens.ext
    rw [Opens.coe_iSup]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨b, hb⟩
      cases b
      · exact hVU hb
      · exact (show x ∈ (U : Set E) \ K from hb).1
    · intro hx
      by_cases hk : x ∈ K
      · exact ⟨false, hKV ⟨hx, hk⟩⟩
      · exact ⟨true, ⟨hx, hk⟩⟩
  let w : ∀ b, AffineSobolevSpace (O b) k
    | false => u
    | true => 0
  let F : E → ℝ := (V : Set E).indicator (Wkp.value k u : E → ℝ)
  have hF (b : Bool) :
      (Wkp.value k (w b) : E → ℝ) =ᵐ[(volume : Measure E).restrict (O b)] F := by
    cases b
    · change (Wkp.value k u : E → ℝ) =ᵐ[(volume : Measure E).restrict V] F
      filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx
      exact (indicator_of_mem hx _).symm
    · change (Wkp.value k (0 : AffineSobolevSpace Z k) : E → ℝ) =ᵐ[(volume : Measure E).restrict Z] F
      rw [← Wkp.valueL_apply, map_zero]
      refine (Lp.coeFn_zero _ _ _).trans ?_
      rw [ae_restrict_iff' V.isOpen.measurableSet] at hs
      filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem Z.isOpen.measurableSet] with x hx hxZ
      change (0 : ℝ) = (V : Set E).indicator (Wkp.value k u : E → ℝ) x
      by_cases hV : x ∈ V
      · rw [indicator_of_mem hV]
        exact (hx hV hxZ.2).symm
      · exact (indicator_of_notMem hV _).symm
  obtain ⟨v, hv, hN⟩ := exists_Wkp_of_finiteCover_semiclassical O hO h k w hF
  refine ⟨v, hv, hN.trans_eq ?_⟩
  simp only [Fintype.sum_bool]
  change semiclassicalWkpNormSq h k (0 : AffineSobolevSpace Z k) + semiclassicalWkpNormSq h k u = _
  have hn : semiclassicalWkpNormSq h k (0 : AffineSobolevSpace Z k) = 0 := by
    simpa using semiclassicalWkpNormSq_smul h 0 k (0 : AffineSobolevSpace Z k)
  rw [hn, zero_add]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_Wkp_relative_zeroExtension
