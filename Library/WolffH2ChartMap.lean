import WolffH2ChartPullbackL

noncomputable section

set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Fixed quantitative bounds for a chart map used in the order-two
forcing extension. The constants only refer to its source window. -/
structure H2ChartMap (U V : Opens E) (Φ : E → E) where
  smooth : ContDiff ℝ ∞ Φ
  injOn : InjOn Φ U
  mapsTo : MapsTo Φ U V
  opBound : ℝ
  detFloor : ℝ
  jetBound : ℝ
  detFloor_pos : 0 < detFloor
  jetBound_nonneg : 0 ≤ jetBound
  op_le : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ opBound
  det_ge : ∀ x ∈ (U : Set E), detFloor ≤ |(fderiv ℝ Φ x).det|
  jet_le : ∀ i j : Fin 2, ∀ x ∈ U, let a (y : E) := (fderiv ℝ Φ y (e j)) i
    |a x| ≤ jetBound ∧ ‖∇ a x‖ ≤ jetBound

namespace H2ChartMap

variable {U V : Opens E} {Φ : E → E} (G : H2ChartMap U V Φ)

/-- The same chart and constants may be used on a smaller source
and any target to which that smaller source maps. -/
def restrict {U₀ V₀ : Opens E} (hU : U₀ ≤ U) (hMap : MapsTo Φ U₀ V₀) : H2ChartMap U₀ V₀ Φ where
  smooth := G.smooth
  injOn := G.injOn.mono hU
  mapsTo := hMap
  opBound := G.opBound
  detFloor := G.detFloor
  jetBound := G.jetBound
  detFloor_pos := G.detFloor_pos
  jetBound_nonneg := G.jetBound_nonneg
  op_le x hx := G.op_le x (hU hx)
  det_ge x hx := G.det_ge x (hU hx)
  jet_le i j x hx := G.jet_le i j x (hU hx)

include G in
/-- A null exceptional set in the target chart remains null after
pullback to the source window. -/
theorem pullback_ae_eq {u v : E → ℝ}
    (huv : u =ᵐ[(volume : Measure E).restrict V] v) :
    u ∘ Φ =ᵐ[(volume : Measure E).restrict U] v ∘ Φ := by
  have hΦd : DifferentiableOn ℝ Φ (U : Set E) :=
    (G.smooth.differentiable (by simp)).differentiableOn
  have hMap := map_restrict_le_smul_restrict_of_differentiableOn (volume : Measure E)
    U.isOpen hΦd G.injOn G.mapsTo G.detFloor_pos G.det_ge
  apply ae_comp_of_map_absolutelyContinuous G.smooth.continuous.aemeasurable
    (Measure.absolutelyContinuous_of_le_smul hMap) huv

include G in
/-- The fixed bounded order-two pullback furnished by the chart bounds. -/
theorem exists_pullbackL :
    ∃ (C : ℝ) (P : AffineSobolevSpace V 2 →L[ℝ] AffineSobolevSpace U 2), 0 ≤ C ∧
      (∀ u, (Wkp.value 2 (P u) : E → ℝ) =ᵐ[(volume : Measure E).restrict U]
        (Wkp.value 2 u : E → ℝ) ∘ Φ) ∧
      ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → ∀ u,
        semiclassicalWkpNormSq h 2 (P u) ≤ C * semiclassicalWkpNormSq h 2 u :=
  exists_H2_chart_pullbackL Φ G.smooth G.injOn G.mapsTo G.detFloor_pos G.jetBound_nonneg
    G.op_le G.det_ge G.jet_le

/-- Compactness gives the uniform coordinate bounds for a fixed
smooth embedding whose derivative is invertible on the chosen window. -/
theorem nonempty_of_compact {K : Set E} (hK : IsCompact K) (hUK : (U : Set E) ⊆ K)
    (hΦ : ContDiff ℝ ∞ Φ) (hInj : InjOn Φ U) (hMap : MapsTo Φ U V)
    (hInv : ∀ x ∈ K, (fderiv ℝ Φ x).det ≠ 0) :
    Nonempty (H2ChartMap U V Φ) := by
  classical
  have hDcont : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by simp)
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hDcont.continuousOn
  have hDetCont : Continuous (fun x => |(fderiv ℝ Φ x).det|) :=
    continuous_abs.comp (ContinuousLinearMap.continuous_det.comp hDcont)
  have hm : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ |(fderiv ℝ Φ x).det| := by
    by_cases hKne : K.Nonempty
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hKne hDetCont.continuousOn
      exact ⟨|(fderiv ℝ Φ x).det|, abs_pos.mpr (hInv x hx), fun y hy => hmin hy⟩
    · exact ⟨1, zero_lt_one, fun x hx => (hKne ⟨x, hx⟩).elim⟩
  obtain ⟨m, hmpos, hmFloor⟩ := hm
  let a (i j : Fin 2) (x : E) := (fderiv ℝ Φ x (e j)) i
  have ha (i j : Fin 2) : ContDiff ℝ ∞ (a i j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      ((hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  choose A hA using fun i j => hK.exists_bound_of_continuousOn (ha i j).continuous.continuousOn
  choose B hB using fun i j =>
    hK.exists_bound_of_continuousOn ((ha i j).continuous_fderiv (by simp)).continuousOn
  let total := ∑ i : Fin 2, ∑ j : Fin 2, (|A i j| + |B i j|)
  have hN (i j : Fin 2) : 0 ≤ |A i j| + |B i j| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hTotal : 0 ≤ total := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hN i j
  have hTerm (i j : Fin 2) : |A i j| + |B i j| ≤ total := by
    have h₁ : |A i j| + |B i j| ≤ ∑ j, (|A i j| + |B i j|) :=
      Finset.single_le_sum (f := fun j => |A i j| + |B i j|) (fun j _ => hN i j) (Finset.mem_univ j)
    have h₂ : (∑ j, (|A i j| + |B i j|)) ≤ total :=
      Finset.single_le_sum (f := fun i => ∑ j, (|A i j| + |B i j|))
        (fun i _ => Finset.sum_nonneg fun j _ => hN i j) (Finset.mem_univ i)
    exact h₁.trans h₂
  refine ⟨⟨hΦ, hInj, hMap, L, m, total, hmpos, hTotal,
    fun x hx => hL x (hUK hx), fun x hx => hmFloor x (hUK hx), ?_⟩⟩
  intro i j x hx
  have hAL : A i j ≤ total :=
    (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg (B i j))).trans (hTerm i j))
  have hBL : B i j ≤ total :=
    (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg (A i j))).trans (hTerm i j))
  refine ⟨?_, ?_⟩
  · change |a i j x| ≤ _
    rw [← Real.norm_eq_abs]
    exact (hA i j x (hUK hx)).trans hAL
  · change ‖∇ (a i j) x‖ ≤ _
    rw [norm_gradient_eq_norm_fderiv]
    exact (hB i j x (hUK hx)).trans hBL

end H2ChartMap

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.H2ChartMap.pullback_ae_eq
#print axioms PLaplaceGenus.Wolff.H2ChartMap.exists_pullbackL
