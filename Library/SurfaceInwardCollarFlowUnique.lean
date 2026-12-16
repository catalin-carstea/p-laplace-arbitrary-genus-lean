import SurfaceInwardCollarFlowCurve
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Uniqueness of forward integral curves of an inward field

(c) Two forward integral curves of a smooth inward field from the same point agree on their
common time interval `[0, T)`, also when the starting point lies on the boundary.
-/

open Set Filter Function Topology Bundle Metric
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceInwardCollar

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- A solution of `f' = W ∘ f` on `(0, ε)`, continuous on `[0, ε]`, with `W` continuous at
`f 0`, has right derivative `W (f t)` at every `t ∈ [0, ε)`, including the endpoint `0`. -/
theorem hasDerivWithinAt_Ici_of_ode {W : E2 → E2} {g : ℝ → E2} {ε : ℝ} (hε : 0 < ε)
    (hc : ContinuousOn g (Icc 0 ε)) (hd : ∀ t ∈ Ioo 0 ε, HasDerivAt g (W (g t)) t)
    (hW : ContinuousAt W (g 0)) :
    ∀ t ∈ Ico 0 ε, HasDerivWithinAt g (W (g t)) (Ici t) t := by
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · subst h
    have hcw : ContinuousWithinAt g (Ioo 0 ε) 0 :=
      (hc 0 ⟨le_rfl, hε.le⟩).mono Ioo_subset_Icc_self
    have hnhds : Ioo 0 ε ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε
    refine hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) hcw hnhds ?_
    have hg : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
      have := hcw.tendsto
      rwa [nhdsWithin_Ioo_eq_nhdsGT hε] at this
    have hlim : Tendsto (fun t => W (g t)) (𝓝[>] 0) (𝓝 (W (g 0))) := hW.tendsto.comp hg
    refine hlim.congr' ?_
    filter_upwards [hnhds] with t ht
    exact (hd t ht).deriv.symm
  · exact (hd t ⟨h, ht.2⟩).hasDerivWithinAt


variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- Local step of forward uniqueness: two forward integral curves from the same point agree at
some positive time. -/
theorem exists_pos_eq_of_forward {V : (x : M) → TangentSpace (𝓡∂ 2) x}
    (hV : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 2) M)))
    {γ δ : ℝ → M} {T : ℝ} (hT : 0 < T) (h0 : γ 0 = δ 0)
    (hγc : ContinuousOn γ (Ico 0 T)) (hδc : ContinuousOn δ (Ico 0 T))
    (hγ : IsMIntegralCurveOn γ V (Ioo 0 T)) (hδ : IsMIntegralCurveOn δ V (Ioo 0 T)) :
    ∃ t₀ ∈ Ioo 0 T, γ t₀ = δ t₀ := by
  set x := γ 0
  set φ := extChartAt (𝓡∂ 2) x
  obtain ⟨s, hso, hps, W, hW, hWeq⟩ := exists_chartField_extension hV x
  have hWp : ContDiffAt ℝ ∞ W (φ x) := hW.contDiffAt (hso.mem_nhds hps)
  obtain ⟨K, n, hn, hlip⟩ := (hWp.of_le (by simp)).exists_lipschitzOnWith
  set s' := n ∩ s
  have hs' : s' ∈ 𝓝 (φ x) := inter_mem hn (hso.mem_nhds hps)
  have hN : φ ⁻¹' s' ∩ φ.source ∈ 𝓝 x :=
    inter_mem ((continuousAt_extChartAt x).preimage_mem_nhds hs') (extChartAt_source_mem_nhds x)
  have hγN := (hγc 0 ⟨le_rfl, hT⟩).preimage_mem_nhdsWithin hN
  have hδN := (hδc 0 ⟨le_rfl, hT⟩).preimage_mem_nhdsWithin (h0 ▸ hN)
  rw [nhdsWithin_Ico_eq_nhdsGE hT] at hγN hδN
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 (inter_mem hγN hδN)
  set ε := min (u / 2) (T / 2)
  have hε : 0 < ε := lt_min (half_pos hu) (half_pos hT)
  have hεu : ε < u := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hu)
  have hεT : ε < T := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hT)
  have hIccT : Icc 0 ε ⊆ Ico 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt hεT⟩
  have hmem : ∀ t ∈ Icc 0 ε, (γ t ∈ φ ⁻¹' s' ∩ φ.source) ∧ (δ t ∈ φ ⁻¹' s' ∩ φ.source) :=
    fun t ht => hsub ⟨ht.1, ht.2.trans_lt hεu⟩
  -- coordinate equation for an integral curve that stays in the chart on `(0, ε)`
  have hcoord : ∀ c : ℝ → M, IsMIntegralCurveOn c V (Ioo 0 T) →
      (∀ t ∈ Icc 0 ε, c t ∈ φ ⁻¹' s' ∩ φ.source) →
      ∀ t ∈ Ioo 0 ε, HasDerivAt (φ ∘ c) (W ((φ ∘ c) t)) t := by
    intro c hc hcm t ht
    have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hεT⟩
    have hct := hcm t (Ioo_subset_Icc_self ht)
    have hd := ((hc t htT).hasMFDerivAt (Ioo_mem_nhds htT.1 htT.2)).hasDerivAt_extChartAt_comp
      hct.2
    have hWc : W (φ (c t)) = chartField V x (φ (c t)) :=
      (hWeq _ hct.1.2 (extChartAt_coord_nonneg x (c t))).2
    simp only [Function.comp_apply]
    rw [hWc, chartField_eq, φ.left_inv hct.2]
    exact hd
  have hcont : ∀ c : ℝ → M, ContinuousOn c (Ico 0 T) →
      (∀ t ∈ Icc 0 ε, c t ∈ φ ⁻¹' s' ∩ φ.source) → ContinuousOn (φ ∘ c) (Icc 0 ε) :=
    fun c hc hcm => (continuousOn_extChartAt x).comp (hc.mono hIccT) (fun t ht => (hcm t ht).2)
  have hWc : ContinuousAt W (φ x) := hWp.continuousAt
  have hγm : ∀ t ∈ Icc 0 ε, γ t ∈ φ ⁻¹' s' ∩ φ.source := fun t ht => (hmem t ht).1
  have hδm : ∀ t ∈ Icc 0 ε, δ t ∈ φ ⁻¹' s' ∩ φ.source := fun t ht => (hmem t ht).2
  have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => W) (s := fun _ => s')
    (K := K) (fun _ _ => hlip.mono inter_subset_left) (hcont γ hγc hγm)
    (hasDerivWithinAt_Ici_of_ode hε (hcont γ hγc hγm) (hcoord γ hγ hγm) (by simpa using hWc))
    (fun t ht => (hγm t (Ico_subset_Icc_self ht)).1)
    (hcont δ hδc hδm)
    (hasDerivWithinAt_Ici_of_ode hε (hcont δ hδc hδm) (hcoord δ hδ hδm)
      (by simpa [h0] using hWc))
    (fun t ht => (hδm t (Ico_subset_Icc_self ht)).1)
    (congrArg φ h0)
  have hmid : ε / 2 ∈ Icc 0 ε := ⟨by positivity, by linarith⟩
  refine ⟨ε / 2, ⟨by positivity, by linarith⟩, ?_⟩
  exact φ.injOn (hγm _ hmid).2 (hδm _ hmid).2 (heq hmid)

/-- **(c) Uniqueness of forward integral curves.** Two forward integral curves of a smooth
inward field, continuous on `[0, T)`, integral curves on `(0, T)`, and with the same starting
point, agree on `[0, T)`. The starting point may lie on the boundary. -/
theorem forward_integralCurve_unique [T2Space M] {V : (x : M) → TangentSpace (𝓡∂ 2) x}
    (hV : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 2) M)))
    (hVin : ∀ x ∈ (𝓡∂ 2).boundary M, ∀ w : M, x ∈ (chartAt (EuclideanHalfSpace 2) w).source →
      0 < tangentCoordChange (𝓡∂ 2) x w x (V x) 0)
    {γ δ : ℝ → M} {T : ℝ} (h0 : γ 0 = δ 0)
    (hγc : ContinuousOn γ (Ico 0 T)) (hδc : ContinuousOn δ (Ico 0 T))
    (hγ : IsMIntegralCurveOn γ V (Ioo 0 T)) (hδ : IsMIntegralCurveOn δ V (Ioo 0 T)) :
    EqOn γ δ (Ico 0 T) := by
  intro t ht
  have hT : 0 < T := ht.1.trans_lt ht.2
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]; exact h0
  obtain ⟨t₀, ht₀, heq⟩ := exists_pos_eq_of_forward hV hT h0 hγc hδc hγ hδ
  have hint : ∀ t ∈ Ioo 0 T, (𝓡∂ 2).IsInteriorPoint (γ t) := fun t ht =>
    IsMIntegralCurveOn.mem_interior (inward_self hVin) hγ (by rwa [isOpen_Ioo.interior_eq])
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff ht₀ hint (hV.of_le (by simp)) hγ hδ heq
    ⟨h, ht.2⟩

end PLaplaceGenus.SurfaceInwardCollar

#print axioms PLaplaceGenus.SurfaceInwardCollar.forward_integralCurve_unique
