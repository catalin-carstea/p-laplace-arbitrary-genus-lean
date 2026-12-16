import SurfaceInwardCollarFlowUnique

/-!
# A uniform forward time and the push-in map

(d) On a compact surface, forward integral curves of a smooth inward field exist from every point
on a common interval `[0, T)`. Choosing one per point gives the forward flow `Fl`, characterised by
uniqueness, and for `τ ∈ (0, T)` the push-in map `ψ = Fl · τ` sends the surface into its interior
and is injective.
-/

open Set Filter Function Topology Bundle Metric
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceInwardCollar

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- **Uniform forward existence time** on a compact surface. -/
theorem exists_uniform_forward_integralCurve [CompactSpace M]
    {V : (x : M) → TangentSpace (𝓡∂ 2) x}
    (hV : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 2) M)))
    (hVin : ∀ x ∈ (𝓡∂ 2).boundary M, ∀ w : M, x ∈ (chartAt (EuclideanHalfSpace 2) w).source →
      0 < tangentCoordChange (𝓡∂ 2) x w x (V x) 0) :
    ∃ T > 0, ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ ContinuousOn γ (Ico 0 T) ∧
      IsMIntegralCurveOn γ V (Ioo 0 T) ∧ ∀ t ∈ Ioo 0 T, γ t ∈ (𝓡∂ 2).interior M := by
  choose N hN Tf hTf hcurve using exists_forward_integralCurve hV hVin
  obtain ⟨t, -, hcover⟩ := isCompact_univ.elim_nhds_subcover N (fun x _ => hN x)
  by_cases hM : Nonempty M
  swap
  · exact ⟨1, one_pos, fun x => (hM ⟨x⟩).elim⟩
  obtain ⟨x₀⟩ := hM
  have hne : t.Nonempty := by
    have := hcover (mem_univ x₀)
    simp only [mem_iUnion] at this
    obtain ⟨a, ha, -⟩ := this
    exact ⟨a, ha⟩
  obtain ⟨a₀, ha₀, hmin⟩ := t.exists_min_image Tf hne
  refine ⟨Tf a₀, hTf a₀, fun x => ?_⟩
  have := hcover (mem_univ x)
  simp only [mem_iUnion] at this
  obtain ⟨a, ha, hxa⟩ := this
  obtain ⟨γ, hγ0, hγc, hγ, hγi⟩ := hcurve a x hxa
  have hle := hmin a ha
  refine ⟨γ, hγ0, hγc.mono (Ico_subset_Ico_right hle), hγ.mono (Ioo_subset_Ioo_right hle),
    fun s hs => hγi s ⟨hs.1, hs.2.trans_le hle⟩⟩

/-- **(d) The forward flow and the push-in map.** On a compact Hausdorff surface with a smooth
field that is strictly inward along the boundary there are `T > 0` and `Fl : M → ℝ → M` such that
* `Fl x` is a forward integral curve from `x` on `[0, T)`,
* every forward integral curve from `x` on `[0, T')`, `T' ≤ T`, agrees with `Fl x` there,
* `Fl x t` is an interior point for `t ∈ (0, T)`,
* for every `τ ∈ (0, T)`, the map `x ↦ Fl x τ` is injective. -/
theorem exists_forward_flow [CompactSpace M] [T2Space M]
    {V : (x : M) → TangentSpace (𝓡∂ 2) x}
    (hV : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 2) M)))
    (hVin : ∀ x ∈ (𝓡∂ 2).boundary M, ∀ w : M, x ∈ (chartAt (EuclideanHalfSpace 2) w).source →
      0 < tangentCoordChange (𝓡∂ 2) x w x (V x) 0) :
    ∃ T > 0, ∃ Fl : M → ℝ → M,
      (∀ x, Fl x 0 = x ∧ ContinuousOn (Fl x) (Ico 0 T) ∧ IsMIntegralCurveOn (Fl x) V (Ioo 0 T)) ∧
      (∀ x (γ : ℝ → M) (T' : ℝ), T' ≤ T → γ 0 = x → ContinuousOn γ (Ico 0 T') →
        IsMIntegralCurveOn γ V (Ioo 0 T') → EqOn γ (Fl x) (Ico 0 T')) ∧
      (∀ x, ∀ t ∈ Ioo 0 T, Fl x t ∈ (𝓡∂ 2).interior M) ∧
      (∀ τ ∈ Ioo 0 T, Injective fun x => Fl x τ) := by
  obtain ⟨T, hT, hex⟩ := exists_uniform_forward_integralCurve hV hVin
  choose Fl hFl0 hFlc hFl hFli using hex
  refine ⟨T, hT, Fl, fun x => ⟨hFl0 x, hFlc x, hFl x⟩, ?_, hFli, ?_⟩
  · intro x γ T' hT' hγ0 hγc hγ
    exact forward_integralCurve_unique hV hVin (hγ0.trans (hFl0 x).symm) hγc
      ((hFlc x).mono (Ico_subset_Ico_right hT')) hγ ((hFl x).mono (Ioo_subset_Ioo_right hT'))
  · intro τ hτ x y hxy
    -- backward uniqueness from time `τ` inside the interior
    have hint : ∀ t ∈ Ioo 0 T, (𝓡∂ 2).IsInteriorPoint (Fl x t) := fun t ht => hFli x t ht
    have heq : EqOn (Fl x) (Fl y) (Ioo 0 T) :=
      isMIntegralCurveOn_Ioo_eqOn_of_contMDiff hτ hint (hV.of_le (by simp)) (hFl x) (hFl y) hxy
    -- let the time tend to `0⁺`
    have hlim : ∀ z, Tendsto (Fl z) (𝓝[>] 0) (𝓝 z) := by
      intro z
      have h := (hFlc z 0 ⟨le_rfl, hT⟩).tendsto
      rw [hFl0 z, nhdsWithin_Ico_eq_nhdsGE hT] at h
      exact h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hev : Fl x =ᶠ[𝓝[>] 0] Fl y := by
      filter_upwards [Ioo_mem_nhdsGT hT] with t ht using heq ht
    exact tendsto_nhds_unique (hlim x) ((hlim y).congr' hev.symm)

end PLaplaceGenus.SurfaceInwardCollar

#print axioms PLaplaceGenus.SurfaceInwardCollar.exists_uniform_forward_integralCurve
#print axioms PLaplaceGenus.SurfaceInwardCollar.exists_forward_flow
