import SurfaceInwardCollarFlowChart
import TauCeti.Geometry.Manifold.IntegralCurve.Basic

-- BRIDGE-RESTORED: 4d91513 declaration dropped by 66dd4d8 IntegralCurve.Basic; statement unchanged
section BridgeRestored

open Bundle Function Manifold Set
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

namespace TauCeti

/-- A curve in the model space which stays in the interior of the chart target and solves the
coordinate equation of a vector field on an open set of times gives an integral curve of the
field on the manifold, after applying the inverse extended chart. -/
private theorem isMIntegralCurveOn_extChartAt_symm_comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (v : (x : M) → TangentSpace I x) (a : M) {f : ℝ → E}
    {s : Set ℝ} (hs : IsOpen s)
    (hmem : ∀ t ∈ s, f t ∈ interior (extChartAt I a).target)
    (hderiv : ∀ t ∈ s, HasDerivAt f (trivializationAt E (TangentSpace I) a
      (⟨(extChartAt I a).symm (f t), v ((extChartAt I a).symm (f t))⟩ :
        TangentBundle I M)).2 t) :
    IsMIntegralCurveOn ((extChartAt I a).symm ∘ f) v s := by
  refine IsMIntegralCurveAt.isMIntegralCurveOn fun t ht ↦ ?_
  apply IsMIntegralCurveAt.of_extChartAt_symm
  · filter_upwards [hs.mem_nhds ht] with r hr
    exact hmem r hr
  · filter_upwards [hs.mem_nhds ht] with r hr
    have hw_eq (z : E) : (trivializationAt E (TangentSpace I) a
        (⟨(extChartAt I a).symm z, v ((extChartAt I a).symm z)⟩ : TangentBundle I M)).2 =
        tangentCoordChange I ((extChartAt I a).symm z) a ((extChartAt I a).symm z)
          (v ((extChartAt I a).symm z)) := by
      -- The fibre coordinate of the preferred trivialization is the second coordinate of the
      -- tangent-bundle chart, whose conversion to `tangentCoordChange` is recorded explicitly.
      change (chartAt (ModelProd H E)
        (⟨a, 0⟩ : TangentBundle I M)
        (⟨(extChartAt I a).symm z, v ((extChartAt I a).symm z)⟩ :
          TangentBundle I M)).2 = _
      exact TangentBundle.coe_chartAt_snd
    simpa only [hw_eq] using hderiv r hr

end TauCeti

end BridgeRestored


/-!
# Forward integral curves of an inward field on a surface with boundary

(b) existence of forward integral curves from every point (boundary points included), with a
locally uniform existence time; (c) their uniqueness.
-/

open Set Filter Function Topology Bundle Metric
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceInwardCollar

local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- Chart-independent inwardness gives inwardness in the point's own chart. -/
theorem inward_self {V : (x : M) → TangentSpace (𝓡∂ 2) x}
    (hVin : ∀ x ∈ (𝓡∂ 2).boundary M, ∀ w : M, x ∈ (chartAt (EuclideanHalfSpace 2) w).source →
      0 < tangentCoordChange (𝓡∂ 2) x w x (V x) 0) :
    ∀ x ∈ (𝓡∂ 2).boundary M, 0 < (show E2 from V x) 0 := by
  intro x hx
  have h := hVin x hx x (mem_chart_source _ x)
  have e := tangentCoordChange_self (I := 𝓡∂ 2) (x := x) (z := x) (v := V x)
    (mem_extChartAt_source x)
  rw [e] at h
  exact h

theorem isOpen_halfPlane_pos : IsOpen {z : E2 | 0 < z 0} :=
  isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous

/-- **(b) Forward integral curves.** Every point `a` has a neighbourhood `N` and a time `T > 0`
such that from every `x ∈ N` there is a forward integral curve of `V` on `[0, T)`: it starts at
`x`, is continuous on `[0, T)`, is an integral curve on `(0, T)`, and lies in the interior of the
surface at all positive times. -/
theorem exists_forward_integralCurve {V : (x : M) → TangentSpace (𝓡∂ 2) x}
    (hV : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 2) M)))
    (hVin : ∀ x ∈ (𝓡∂ 2).boundary M, ∀ w : M, x ∈ (chartAt (EuclideanHalfSpace 2) w).source →
      0 < tangentCoordChange (𝓡∂ 2) x w x (V x) 0)
    (a : M) :
    ∃ N ∈ 𝓝 a, ∃ T > 0, ∀ x ∈ N, ∃ γ : ℝ → M, γ 0 = x ∧ ContinuousOn γ (Ico 0 T) ∧
      IsMIntegralCurveOn γ V (Ioo 0 T) ∧ ∀ t ∈ Ioo 0 T, γ t ∈ (𝓡∂ 2).interior M := by
  obtain ⟨s, hso, hps, W, hW, hWeq⟩ := exists_chartField_extension hV a
  have hin : ∀ q ∈ s, q 0 = 0 → 0 < W q 0 := fun q hq h0 => by
    obtain ⟨ht, he⟩ := hWeq q hq h0.ge
    rw [he]
    exact chartField_inward hVin ht h0
  obtain ⟨Φ, -, hΦ0, -, U, hU, T, hT, hΦ⟩ :=
    exists_forward_halfPlane_localFlow W hW (hso.mem_nhds hps) hin
  refine ⟨(extChartAt (𝓡∂ 2) a).source ∩ extChartAt (𝓡∂ 2) a ⁻¹' U,
    inter_mem (extChartAt_source_mem_nhds a) ((continuousAt_extChartAt a).preimage_mem_nhds hU),
    T / 2, by positivity, fun x hx => ?_⟩
  set q := extChartAt (𝓡∂ 2) a x
  obtain ⟨hloc, hpos⟩ := hΦ q hx.2
  have hpos' := hpos (extChartAt_coord_nonneg a x)
  have hsub : ∀ t ∈ Ico 0 (T / 2), t ∈ Ioo (-T) T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnonneg : ∀ t ∈ Ico 0 (T / 2), 0 ≤ Φ q t 0 := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hΦ0]; exact extChartAt_coord_nonneg a x
    · exact (hpos' t ⟨h, ht.2.le⟩).le
  have htarget : ∀ t ∈ Ico 0 (T / 2), Φ q t ∈ (extChartAt (𝓡∂ 2) a).target ∧
      W (Φ q t) = chartField V a (Φ q t) := fun t ht =>
    hWeq _ (hloc t (hsub t ht)).2 (hnonneg t ht)
  have hIoo : Ioo 0 (T / 2) ⊆ Ico 0 (T / 2) := Ioo_subset_Ico_self
  have hcurve : IsMIntegralCurveOn ((extChartAt (𝓡∂ 2) a).symm ∘ Φ q) V (Ioo 0 (T / 2)) := by
    refine TauCeti.isMIntegralCurveOn_extChartAt_symm_comp (I := 𝓡∂ 2) V a
      (f := Φ q) (s := Ioo 0 (T / 2)) isOpen_Ioo ?_ ?_
    · intro t ht
      exact interior_maximal (t := s ∩ {z : E2 | 0 < z 0})
        (fun z hz => (hWeq z hz.1 hz.2.le).1) (hso.inter isOpen_halfPlane_pos)
        ⟨(hloc t (hsub t (hIoo ht))).2, hpos' t ⟨ht.1, ht.2.le⟩⟩
    · intro t ht
      have h := (hloc t (hsub t (hIoo ht))).1
      rw [(htarget t (hIoo ht)).2] at h
      exact h
  refine ⟨(extChartAt (𝓡∂ 2) a).symm ∘ Φ q, ?_, ?_, hcurve, fun t ht => ?_⟩
  · simp only [Function.comp_apply, hΦ0]
    exact (extChartAt (𝓡∂ 2) a).left_inv hx.1
  · refine (continuousOn_extChartAt_symm a).comp (fun t ht => ?_) (fun t ht => (htarget t ht).1)
    exact (hloc t (hsub t ht)).1.continuousAt.continuousWithinAt
  · exact IsMIntegralCurveOn.mem_interior (inward_self hVin) hcurve
      (by rw [isOpen_Ioo.interior_eq]; exact ht)

end PLaplaceGenus.SurfaceInwardCollar

#print axioms PLaplaceGenus.SurfaceInwardCollar.exists_forward_integralCurve
