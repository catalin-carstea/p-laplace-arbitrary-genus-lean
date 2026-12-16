import SurfaceInwardCollarFlowPush
import SurfaceInwardCollarFlowGlobal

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
# The inward push-in embedding of a compact surface with boundary

Chart by chart, the forward integral curves of the inward field are read off a globally smooth
model flow. On a compact surface finitely many charts suffice; by uniqueness the forward flow at a
small fixed time `τ` is locally `chart⁻¹ ∘ Φ(·, τ) ∘ chart`, where `Φ(·, τ)` is a diffeomorphism
of the plane with inverse `Φ(·, -τ)`. Hence the time-`τ` map is smooth, injective, lands in the
interior, and has bijective differential everywhere, boundary points included.
-/

open Set Filter Function Topology Bundle Metric
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceInwardCollar

local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- **Chartwise forward flow with a globally smooth model flow.** -/
theorem exists_chart_global_flow {V : (x : M) → TangentSpace (𝓡∂ 2) x}
    (hV : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 2) M)))
    (hVin : ∀ x ∈ (𝓡∂ 2).boundary M, ∀ w : M, x ∈ (chartAt (EuclideanHalfSpace 2) w).source →
      0 < tangentCoordChange (𝓡∂ 2) x w x (V x) 0)
    (a : M) :
    ∃ Φ : E2 → ℝ → E2, ContDiff ℝ ∞ (fun z : E2 × ℝ => Φ z.1 z.2) ∧ (∀ x, Φ x 0 = x) ∧
      (∀ x t u, Φ x (t + u) = Φ (Φ x t) u) ∧
      ∃ N : Set M, IsOpen N ∧ a ∈ N ∧ N ⊆ (extChartAt (𝓡∂ 2) a).source ∧ ∃ T > 0, ∀ x ∈ N,
        ContinuousOn ((extChartAt (𝓡∂ 2) a).symm ∘ Φ (extChartAt (𝓡∂ 2) a x)) (Ico 0 T) ∧
        IsMIntegralCurveOn ((extChartAt (𝓡∂ 2) a).symm ∘ Φ (extChartAt (𝓡∂ 2) a x)) V
          (Ioo 0 T) ∧
        ∀ t ∈ Ioo 0 T, Φ (extChartAt (𝓡∂ 2) a x) t ∈ interior (extChartAt (𝓡∂ 2) a).target := by
  obtain ⟨s, hso, hps, W, hW, hWeq⟩ := exists_chartField_extension hV a
  have hin : ∀ q ∈ s, q 0 = 0 → 0 < W q 0 := fun q hq h0 => by
    obtain ⟨ht, he⟩ := hWeq q hq h0.ge
    rw [he]
    exact chartField_inward hVin ht h0
  obtain ⟨Φ, hΦ, hΦ0, hΦadd, U, hUo, hpU, T, hT, hΦU⟩ :=
    exists_global_forward_flow hso hW hps hin
  refine ⟨Φ, hΦ, hΦ0, hΦadd, (extChartAt (𝓡∂ 2) a).source ∩ extChartAt (𝓡∂ 2) a ⁻¹' U,
    (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a) hUo,
    ⟨mem_extChartAt_source a, hpU⟩, inter_subset_left, T / 2, by positivity, fun x hx => ?_⟩
  set q := extChartAt (𝓡∂ 2) a x
  obtain ⟨hloc, hpos⟩ := hΦU q hx.2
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
  have hint : ∀ t ∈ Ioo 0 (T / 2), Φ q t ∈ interior (extChartAt (𝓡∂ 2) a).target := by
    intro t ht
    exact interior_maximal (t := s ∩ {z : E2 | 0 < z 0})
      (fun z hz => (hWeq z hz.1 hz.2.le).1) (hso.inter isOpen_halfPlane_pos)
      ⟨(hloc t (hsub t (hIoo ht))).2, hpos' t ⟨ht.1, ht.2.le⟩⟩
  refine ⟨?_, ?_, hint⟩
  · refine (continuousOn_extChartAt_symm a).comp (fun t ht => ?_) (fun t ht => (htarget t ht).1)
    exact (hloc t (hsub t ht)).1.continuousAt.continuousWithinAt
  · refine TauCeti.isMIntegralCurveOn_extChartAt_symm_comp (I := 𝓡∂ 2) V a
      (f := Φ q) (s := Ioo 0 (T / 2)) isOpen_Ioo hint ?_
    intro t ht
    have h := (hloc t (hsub t (hIoo ht))).1
    rw [(htarget t (hIoo ht)).2] at h
    exact h

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- The time-`τ` map of a smooth flow on the plane has bijective derivative everywhere. -/
theorem bijective_fderiv_flow {Φ : E2 → ℝ → E2}
    (hΦ : ContDiff ℝ ∞ (fun z : E2 × ℝ => Φ z.1 z.2)) (hΦ0 : ∀ x, Φ x 0 = x)
    (hΦadd : ∀ x t u, Φ x (t + u) = Φ (Φ x t) u) (τ : ℝ) (q : E2) :
    Bijective (fderiv ℝ (fun y => Φ y τ) q) := by
  have hd : ∀ s, Differentiable ℝ (fun y => Φ y s) := fun s =>
    (hΦ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hinv : ∀ s y, Φ (Φ y s) (-s) = y := by
    intro s y; rw [← hΦadd, add_neg_cancel, hΦ0]
  have hinv' : ∀ s y, Φ (Φ y (-s)) s = y := by
    intro s y; rw [← hΦadd, neg_add_cancel, hΦ0]
  have hleft : (fderiv ℝ (fun y => Φ y (-τ)) (Φ q τ)).comp (fderiv ℝ (fun y => Φ y τ) q) =
      ContinuousLinearMap.id ℝ E2 := by
    rw [← fderiv_comp q ((hd _) _) ((hd _) _)]
    have : (fun y => Φ y (-τ)) ∘ (fun y => Φ y τ) = id := funext (hinv τ)
    rw [this, fderiv_id]
  have hright : (fderiv ℝ (fun y => Φ y τ) q).comp (fderiv ℝ (fun y => Φ y (-τ)) (Φ q τ)) =
      ContinuousLinearMap.id ℝ E2 := by
    have h := fderiv_comp (Φ q τ) ((hd τ) (Φ (Φ q τ) (-τ))) ((hd (-τ)) (Φ q τ))
    have : (fun y => Φ y τ) ∘ (fun y => Φ y (-τ)) = id := funext (hinv' τ)
    rw [this, fderiv_id, hinv τ q] at h
    exact h.symm
  constructor
  · intro u v huv
    have hu := congrArg (fun L : E2 →L[ℝ] E2 => L u) hleft
    have hv := congrArg (fun L : E2 →L[ℝ] E2 => L v) hleft
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_id', id_eq] at hu hv
    rw [← hu, ← hv, huv]
  · intro w
    refine ⟨fderiv ℝ (fun y => Φ y (-τ)) (Φ q τ) w, ?_⟩
    have h := congrArg (fun L : E2 →L[ℝ] E2 => L w) hright
    simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_id', id_eq] using h

/-- **Inward push-in embedding.** A compact Hausdorff smooth surface with boundary has a
smooth injective map into its own interior whose differential is bijective at every point,
boundary points included. It is the time-`τ` map of the forward flow of a smooth vector field
pointing strictly inward along the boundary, for a small `τ > 0`. -/
theorem exists_inward_embedding [CompactSpace M] [T2Space M] :
    ∃ ψ : M → M, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ ∧ Injective ψ ∧
      (∀ x, ψ x ∈ (𝓡∂ 2).interior M) ∧
      (∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) := by
  by_cases hM : Nonempty M
  swap
  · exact ⟨id, contMDiff_id, injective_id, fun x => (hM ⟨x⟩).elim, fun x => (hM ⟨x⟩).elim⟩
  obtain ⟨x₀⟩ := hM
  obtain ⟨V, hVin⟩ := exists_inward_vectorField' (M := M)
  have hV : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 2) M)) := V.contMDiff
  obtain ⟨T₁, hT₁, Fl, -, hFlu, hFli, hFlinj⟩ := exists_forward_flow hV hVin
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
  refine ⟨fun x => Fl x τ, fun x => ?_, hFlinj τ ⟨hτ, hτ1⟩, fun x => hFli x τ ⟨hτ, hτ1⟩,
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

end PLaplaceGenus.SurfaceInwardCollar

#print axioms PLaplaceGenus.SurfaceInwardCollar.exists_chart_global_flow
#print axioms PLaplaceGenus.SurfaceInwardCollar.exists_inward_embedding
