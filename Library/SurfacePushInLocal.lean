import SurfaceInwardCollarFlowEmbed

/-!
# The push-in embedding with its local flow structure

`exists_inward_flow_embedding` is `SurfaceInwardCollar.exists_inward_embedding` together with
the data of its construction: `ψ = Fl(·, τ)` for a forward flow `Fl` with `Fl(·, 0) = id`,
interior values at positive times, and near every point `x` the representation
`Fl y t = chart_a⁻¹ (Φ (chart_a y) t)` for `t ∈ [0, τ]`, where `Φ` is a globally smooth flow
on the plane. (The proof is that of `exists_inward_embedding`, with the extra data exported.)
-/

open Set Filter Function Topology Bundle Metric
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceInwardCollar

local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- **Inward push-in embedding with its flow.** -/
theorem exists_inward_flow_embedding [CompactSpace M] [T2Space M] :
    ∃ ψ : M → M, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ ∧ Injective ψ ∧
      (∀ x, ψ x ∈ (𝓡∂ 2).interior M) ∧
      (∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) ∧
      ∃ τ > 0, ∃ Fl : M → ℝ → M, (∀ x, Fl x τ = ψ x) ∧ (∀ x, Fl x 0 = x) ∧
        (∀ x, ∀ t ∈ Ioc 0 τ, Fl x t ∈ (𝓡∂ 2).interior M) ∧
        ∀ x, ∃ a : M, ∃ Φ : E2 → ℝ → E2, ContDiff ℝ ∞ (fun z : E2 × ℝ => Φ z.1 z.2) ∧
          (∀ q, Φ q 0 = q) ∧ (∀ q t u, Φ q (t + u) = Φ (Φ q t) u) ∧
          ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ (extChartAt (𝓡∂ 2) a).source ∧
          ∀ y ∈ N, ∀ t ∈ Icc 0 τ,
            Φ (extChartAt (𝓡∂ 2) a y) t ∈ (extChartAt (𝓡∂ 2) a).target ∧
            Fl y t = (extChartAt (𝓡∂ 2) a).symm (Φ (extChartAt (𝓡∂ 2) a y) t) := by
  by_cases hM : Nonempty M
  swap
  · exact ⟨id, contMDiff_id, injective_id, fun x => (hM ⟨x⟩).elim, fun x => (hM ⟨x⟩).elim,
      1, one_pos, fun x _ => x, fun x => (hM ⟨x⟩).elim, fun x => rfl, fun x => (hM ⟨x⟩).elim,
      fun x => (hM ⟨x⟩).elim⟩
  obtain ⟨x₀⟩ := hM
  obtain ⟨V, hVin⟩ := exists_inward_vectorField' (M := M)
  have hV : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 2) M)) := V.contMDiff
  obtain ⟨T₁, hT₁, Fl, hFl0, hFlu, hFli, hFlinj⟩ := exists_forward_flow hV hVin
  have hFl0' : ∀ x, Fl x 0 = x := fun x => (hFl0 x).1
  choose Φ hΦ hΦ0 hΦadd N hNo haN hNs TN hTN hcurve using exists_chart_global_flow hV hVin
  obtain ⟨t, -, hcover⟩ :=
    isCompact_univ.elim_nhds_subcover N (fun a _ => (hNo a).mem_nhds (haN a))
  have hfind : ∀ x, ∃ a ∈ t, x ∈ N a := fun x => by
    have := hcover (mem_univ x)
    simpa only [mem_iUnion, exists_prop] using this
  have hne : t.Nonempty := by
    obtain ⟨a, ha, -⟩ := hfind x₀
    exact ⟨a, ha⟩
  obtain ⟨a₀, ha₀, hmin⟩ := t.exists_min_image TN hne
  set τ := min T₁ (TN a₀) / 2 with hτdef
  have hmpos : 0 < min T₁ (TN a₀) := lt_min hT₁ (hTN a₀)
  have hτ : 0 < τ := by positivity
  have hτm : τ < min T₁ (TN a₀) := half_lt_self hmpos
  have hτ1 : τ < T₁ := hτm.trans_le (min_le_left _ _)
  have hτa : ∀ a ∈ t, τ < TN a := fun a ha =>
    (hτm.trans_le (min_le_right _ _)).trans_le (hmin a ha)
  have hloc : ∀ a ∈ t, ∀ y ∈ N a,
      Fl y τ = (extChartAt (𝓡∂ 2) a).symm (Φ a (extChartAt (𝓡∂ 2) a y) τ) := by
    intro a ha y hy
    obtain ⟨hc, hI, -⟩ := hcurve a y hy
    have h0 : ((extChartAt (𝓡∂ 2) a).symm ∘ Φ a (extChartAt (𝓡∂ 2) a y)) 0 = y := by
      simp only [Function.comp_apply, hΦ0]
      exact (extChartAt (𝓡∂ 2) a).left_inv (hNs a hy)
    have h := hFlu y _ (min T₁ (TN a)) (min_le_left _ _) h0
      (hc.mono (Ico_subset_Ico_right (min_le_right _ _)))
      (hI.mono (Ioo_subset_Ioo_right (min_le_right _ _)))
    exact (h ⟨hτ.le, lt_min hτ1 (hτa a ha)⟩).symm
  have hlocal : ∀ x, ∃ a ∈ t, x ∈ N a ∧ (fun y => Fl y τ) =ᶠ[𝓝 x]
      ((extChartAt (𝓡∂ 2) a).symm ∘ (fun q => Φ a q τ) ∘ extChartAt (𝓡∂ 2) a) := by
    intro x
    obtain ⟨a, ha, hx⟩ := hfind x
    refine ⟨a, ha, hx, ?_⟩
    filter_upwards [(hNo a).mem_nhds hx] with y hy using hloc a ha y hy
  have hsrc : ∀ a, ∀ x ∈ N a, x ∈ (chartAt (EuclideanHalfSpace 2) a).source := fun a x hx => by
    simpa only [extChartAt_source] using hNs a hx
  have hflow : ∀ a, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun q => Φ a q τ) := fun a =>
    ((hΦ a).comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hsymm : ∀ a ∈ t, ∀ x ∈ N a, ContMDiffAt 𝓘(ℝ, E2) (𝓡∂ 2) ∞ (extChartAt (𝓡∂ 2) a).symm
      (Φ a (extChartAt (𝓡∂ 2) a x) τ) := fun a ha x hx =>
    (contMDiffOn_extChartAt_symm a).contMDiffAt
      (mem_interior_iff_mem_nhds.1 ((hcurve a x hx).2.2 τ ⟨hτ, hτa a ha⟩))
  have hsmooth : ∀ a ∈ t, ∀ x ∈ N a, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞
      ((extChartAt (𝓡∂ 2) a).symm ∘ (fun q => Φ a q τ) ∘ extChartAt (𝓡∂ 2) a) x :=
    fun a ha x hx =>
      (hsymm a ha x hx).comp x ((hflow a).contMDiffAt.comp x (contMDiffAt_extChartAt' (hsrc a x hx)))
  have hlocT : ∀ a ∈ t, ∀ y ∈ N a, ∀ s ∈ Icc 0 τ,
      Φ a (extChartAt (𝓡∂ 2) a y) s ∈ (extChartAt (𝓡∂ 2) a).target ∧
      Fl y s = (extChartAt (𝓡∂ 2) a).symm (Φ a (extChartAt (𝓡∂ 2) a y) s) := by
    intro a ha y hy s hs
    obtain ⟨hc, hI, hint⟩ := hcurve a y hy
    have hlt : s < TN a := hs.2.trans_lt (hτa a ha)
    refine ⟨?_, ?_⟩
    · rcases hs.1.eq_or_lt with h | h
      · rw [← h, hΦ0]; exact (extChartAt (𝓡∂ 2) a).map_source (hNs a hy)
      · exact interior_subset (hint s ⟨h, hlt⟩)
    · have h0 : ((extChartAt (𝓡∂ 2) a).symm ∘ Φ a (extChartAt (𝓡∂ 2) a y)) 0 = y := by
        simp only [Function.comp_apply, hΦ0]
        exact (extChartAt (𝓡∂ 2) a).left_inv (hNs a hy)
      have h := hFlu y _ (min T₁ (TN a)) (min_le_left _ _) h0
        (hc.mono (Ico_subset_Ico_right (min_le_right _ _)))
        (hI.mono (Ioo_subset_Ioo_right (min_le_right _ _)))
      exact (h ⟨hs.1, lt_min (hs.2.trans_lt hτ1) hlt⟩).symm
  refine ⟨fun x => Fl x τ, fun x => ?_, hFlinj τ ⟨hτ, hτ1⟩, fun x => hFli x τ ⟨hτ, hτ1⟩,
    fun x => ?_, τ, hτ, Fl, fun x => rfl, hFl0', fun x s hs => hFli x s ⟨hs.1, hs.2.trans_lt hτ1⟩,
    fun x => ?_⟩
  · obtain ⟨a, ha, hx, heq⟩ := hlocal x
    exact (hsmooth a ha x hx).congr_of_eventuallyEq heq
  · obtain ⟨a, ha, hx, heq⟩ := hlocal x
    rw [heq.mfderiv_eq]
    have h1 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E2) (extChartAt (𝓡∂ 2) a) x :=
      mdifferentiableAt_extChartAt (hsrc a x hx)
    have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun q => Φ a q τ) (extChartAt (𝓡∂ 2) a x) :=
      (hflow a).contMDiffAt.mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt 𝓘(ℝ, E2) (𝓡∂ 2) (extChartAt (𝓡∂ 2) a).symm
        (Φ a (extChartAt (𝓡∂ 2) a x) τ) := (hsymm a ha x hx).mdifferentiableAt (by simp)
    rw [mfderiv_comp x h3 (h2.comp x h1), mfderiv_comp x h2 h1]
    have b1 : Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) (extChartAt (𝓡∂ 2) a) x) := by
      obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (hNs a hx)
      rw [← he]; exact e.bijective
    have b2 : Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun q => Φ a q τ)
        (extChartAt (𝓡∂ 2) a x)) := by
      rw [mfderiv_eq_fderiv]
      exact bijective_fderiv_flow (hΦ a) (hΦ0 a) (hΦadd a) τ _
    have hz := (hcurve a x hx).2.2 τ ⟨hτ, hτa a ha⟩
    have b3 : Bijective (mfderiv 𝓘(ℝ, E2) (𝓡∂ 2) (extChartAt (𝓡∂ 2) a).symm
        (Φ a (extChartAt (𝓡∂ 2) a x) τ)) := by
      have hr : range (𝓡∂ 2) ∈ 𝓝 (Φ a (extChartAt (𝓡∂ 2) a x) τ) :=
        mem_of_superset (mem_interior_iff_mem_nhds.1 hz)
          (extChartAt_target_subset_range (I := 𝓡∂ 2) a)
      rw [← mfderivWithin_of_mem_nhds hr]
      obtain ⟨e, he⟩ := isInvertible_mfderivWithin_extChartAt_symm (interior_subset hz)
      rw [← he]; exact e.bijective
    rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact b3.comp (b2.comp b1)
  · obtain ⟨a, ha, hx⟩ := hfind x
    exact ⟨a, Φ a, hΦ a, hΦ0 a, hΦadd a, N a, hNo a, hx, hNs a, hlocT a ha⟩

end PLaplaceGenus.SurfaceInwardCollar

#print axioms PLaplaceGenus.SurfaceInwardCollar.exists_inward_flow_embedding
