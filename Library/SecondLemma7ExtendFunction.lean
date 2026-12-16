import SecondLemma7TransferExtension
import SurfacePushInExtendSeeley
import HolChartFormsPartition

/-!
# Lemma 7 for surface 2: smooth functions on `M` extend smoothly to `Y`

For a smoothly immersed realization `R`, every smooth `f : M → ℝ` is `F ∘ R.emb` for a function
`F : Y → ℝ` smooth on all of `Y`. Hence `SecondLemma7FunctionExtensionPremise` holds (with
`N = univ`).

* `exists_contDiffOn_halfSpaceExtension` : a function smooth on a relative neighbourhood of a point
  of the closed half-plane agrees there with a function smooth on an open neighbourhood (Seeley
  extension at boundary points, `exists_contDiffOn_smoothChartExtension`).
* `EnlargedConformalRealization.contMDiffAt_chart_comp_emb` : `chart j ∘ emb` is smooth at every
  point mapped into the source of chart `j`.
* `EnlargedConformalRealization.exists_local_extension` : **local extension.** Near every
  `emb x₀` there is a smooth `G` with `G ∘ emb = f` (Seeley extension of the chart reading of
  `emb`, inverse function theorem, Seeley extension of the reading of `f`).
* `secondLemma7FunctionExtensionPremise_holds` : gluing by a smooth partition of unity on `Y`.
* `secondLemma7ImmersionTransfer_of_comparison`, `secondLemma7ChartPremise_of_comparison`.
-/

noncomputable section
open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- **Smooth extension from a relative neighbourhood in the closed half-plane.** -/
theorem exists_contDiffOn_halfSpaceExtension
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {y₀ : E₂} (hy₀ : y₀ ∈ range (𝓡∂ 2)) {T : Set E₂} (hT : T ∈ 𝓝[range (𝓡∂ 2)] y₀)
    {h : E₂ → V} (hh : ContDiffOn ℝ ∞ h (T ∩ range (𝓡∂ 2))) :
    ∃ U : Set E₂, IsOpen U ∧ y₀ ∈ U ∧ ∃ g : E₂ → V, ContDiffOn ℝ ∞ g U ∧
      EqOn g h (U ∩ range (𝓡∂ 2)) := by
  rw [range_modelWithCornersEuclideanHalfSpace] at hy₀ hT hh ⊢
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhdsWithin_iff.1 hT
  rcases (show (0 : ℝ) ≤ y₀ 0 from hy₀).eq_or_lt with h0 | hpos
  · have hhalf : {x : E₂ | 0 ≤ (x - y₀) 0} = {y : E₂ | 0 ≤ y 0} := by
      ext x; simp [← h0]
    obtain ⟨U, hU, hyU, -, g, hg, hgh⟩ :=
      exists_contDiffOn_smoothChartExtension (F := V) y₀ (half_pos hε) (f := h) (hh.mono (by
        rw [hhalf]
        intro x hx
        exact ⟨hεT ⟨closedBall_subset_ball (half_lt_self hε) hx.1, hx.2⟩, hx.2⟩))
    refine ⟨U, hU, hyU, g, hg, ?_⟩
    rwa [hhalf] at hgh
  · refine ⟨ball y₀ (min ε (y₀ 0)), isOpen_ball, mem_ball_self (lt_min hε hpos), h,
      hh.mono ?_, fun _ _ => rfl⟩
    intro x hx
    have hd : ‖x - y₀‖ < y₀ 0 := (mem_ball_iff_norm.1 hx).trans_le (min_le_right _ _)
    have h1 : ‖(x - y₀) 0‖ ≤ ‖x - y₀‖ := PiLp.norm_apply_le _ _
    have h2 : (x - y₀) 0 = x 0 - y₀ 0 := rfl
    rw [h2, Real.norm_eq_abs] at h1
    have hx2 : 0 ≤ x 0 := by linarith [neg_abs_le (x 0 - y₀ 0)]
    exact ⟨hεT ⟨ball_subset_ball (min_le_left _ _) hx, hx2⟩, hx2⟩

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

omit [T2Space M] in
/-- **Smooth readings in the chart at a point.** If `u` is smooth at every point of an open
`O ∋ x₀`, its reading in the extended chart at `x₀` is smooth on a relative neighbourhood of
`extChartAt x₀ x₀` in the half-plane. -/
theorem exists_contDiffOn_extChartAt_reading
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : M → V} {O : Set M}
    (hO : IsOpen O) (hu : ∀ y ∈ O, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, V) ∞ u y) {x₀ : M} (hx₀ : x₀ ∈ O) :
    ∃ T ∈ 𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) x₀ x₀),
      ContDiffOn ℝ ∞ (u ∘ (extChartAt (𝓡∂ 2) x₀).symm) (T ∩ range (𝓡∂ 2)) := by
  set e := extChartAt (𝓡∂ 2) x₀
  refine ⟨e.target ∩ e.symm ⁻¹' O, inter_mem (extChartAt_target_mem_nhdsWithin x₀)
    (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds (hO.mem_nhds hx₀))), ?_⟩
  rintro w ⟨⟨hwt, hwO⟩, -⟩
  have hys : e.symm w ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
    rw [← extChartAt_source (𝓡∂ 2)]; exact e.map_target hwt
  have h := (contMDiffAt_iff_source_of_mem_source hys).1 (hu _ hwO)
  rw [show extChartAt (𝓡∂ 2) x₀ (e.symm w) = w from e.right_inv hwt] at h
  exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h).mono inter_subset_right

namespace EnlargedConformalRealization

variable {c : ι → RelativelyCompactSurfaceChart M} {hA : OrientedSurfaceCover c}
  {N : InteriorConformalDensity c} (R : EnlargedConformalRealization hA N)

/-- `chart j ∘ emb` is smooth at every point that `emb` maps into the source of chart `j`. -/
theorem contMDiffAt_chart_comp_emb (hE : R.IsSmoothImmersion) {j : R.κ} {y : M}
    (hy : R.emb y ∈ (R.F.chart j).source) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (R.F.chart j ∘ R.emb) y := by
  obtain ⟨k, hk, hsm, -⟩ := hE y
  have hz : R.F.chart k (R.emb y) ∈ R.F.overlap k j := ⟨(R.F.chart k).map_source hk, by
    show (R.F.chart k).symm (R.F.chart k (R.emb y)) ∈ (R.F.chart j).source
    rw [(R.F.chart k).left_inv hk]; exact hy⟩
  have hT : ContDiffAt ℝ ∞ (R.F.transition k j) ((R.F.chart k ∘ R.emb) y) := by
    have hd := R.F.differentiableOn_transition k j
    exact ((hd.contDiffOn (R.F.isOpen_overlap k j)).contDiffAt
      ((R.F.isOpen_overlap k j).mem_nhds hz)).restrict_scalars ℝ
  refine (hT.comp_contMDiffAt hsm).congr_of_eventuallyEq ?_
  have hc : ContinuousAt R.emb y := R.isEmbedding.continuous.continuousAt
  filter_upwards [hc.preimage_mem_nhds ((R.F.chart k).open_source.mem_nhds hk)] with z hz
  simp only [Function.comp_apply, HolChartFamily.transition, (R.F.chart k).left_inv hz]

/-- **Local extension.** For a smoothly immersed realization and a smooth `f : M → ℝ`, near every
`emb x₀` there is a function `G : Y → ℝ`, smooth on an open neighbourhood `U` of `emb x₀`, with
`G (emb x) = f x` whenever `emb x ∈ U`. -/
theorem exists_local_extension (hE : R.IsSmoothImmersion) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (x₀ : M) :
    ∃ U : Set R.Y, IsOpen U ∧ R.emb x₀ ∈ U ∧ ∃ G : R.Y → ℝ,
      (∀ p ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ G p) ∧
        ∀ x, R.emb x ∈ U → G (R.emb x) = f x := by
  classical
  have := isManifold_real_of_complex R.Y
  obtain ⟨j, hj, -, A, hAd⟩ := hE x₀
  set e := extChartAt (𝓡∂ 2) x₀ with he
  set y₀ := e x₀ with hy₀def
  have hy₀ : y₀ ∈ range (𝓡∂ 2) :=
    extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)
  set φ : E₂ → ℂ := (R.F.chart j ∘ R.emb) ∘ e.symm with hφdef
  -- smooth readings of `chart j ∘ emb` and of `f`
  set O : Set M := R.emb ⁻¹' (R.F.chart j).source
  have hO : IsOpen O := (R.F.chart j).open_source.preimage R.isEmbedding.continuous
  obtain ⟨T₁, hT₁, hφs⟩ := exists_contDiffOn_extChartAt_reading (u := R.F.chart j ∘ R.emb) hO
    (fun y hy => R.contMDiffAt_chart_comp_emb hE hy) (x₀ := x₀) hj
  obtain ⟨T₂, hT₂, hfs⟩ := exists_contDiffOn_extChartAt_reading (u := f) isOpen_univ
    (fun y _ => hf y) (x₀ := x₀) (mem_univ _)
  obtain ⟨U₁, hU₁, hyU₁, Eφ, hEφ, hEφeq⟩ := exists_contDiffOn_halfSpaceExtension hy₀ hT₁ hφs
  obtain ⟨U₂, hU₂, hyU₂, g, hg, hgeq⟩ := exists_contDiffOn_halfSpaceExtension hy₀ hT₂ hfs
  -- the derivative of the extension at `y₀` is `A`
  have hEφd : ContDiffAt ℝ ∞ Eφ y₀ := hEφ.contDiffAt (hU₁.mem_nhds hyU₁)
  have hAE : HasFDerivWithinAt Eφ (A : E₂ →L[ℝ] ℂ) (range (𝓡∂ 2)) y₀ := by
    refine hAd.congr_of_eventuallyEq ?_ (hEφeq ⟨hyU₁, hy₀⟩)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU₁.mem_nhds hyU₁), self_mem_nhdsWithin]
      with w h1 h2
    exact hEφeq ⟨h1, h2⟩
  have hdiff : DifferentiableAt ℝ Eφ y₀ := hEφd.differentiableAt (by simp)
  have hfd : fderiv ℝ Eφ y₀ = (A : E₂ →L[ℝ] ℂ) :=
    ((𝓡∂ 2).uniqueDiffOn y₀ hy₀).eq hdiff.hasFDerivAt.hasFDerivWithinAt hAE
  have hEd : HasFDerivAt Eφ (A : E₂ →L[ℝ] ℂ) y₀ := hfd ▸ hdiff.hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set Φ := hEφd.toOpenPartialHomeomorph Eφ hEd hn
  -- restrict to where the derivative is invertible and both extensions are smooth
  set W₀ : Set E₂ := (U₁ ∩ fderiv ℝ Eφ ⁻¹'
    range ((↑) : (E₂ ≃L[ℝ] ℂ) → (E₂ →L[ℝ] ℂ))) ∩ U₂ with hW₀def
  have hW₀ : IsOpen W₀ :=
    ((hEφ.continuousOn_fderiv_of_isOpen hU₁ (by simp)).isOpen_inter_preimage hU₁
      ContinuousLinearEquiv.isOpen).inter hU₂
  have hyW₀ : y₀ ∈ W₀ := ⟨⟨hyU₁, ⟨A, hfd.symm⟩⟩, hyU₂⟩
  set Ψ := Φ.restrOpen W₀ hW₀
  have hΨsrc : Ψ.source = Φ.source ∩ W₀ := rfl
  have hΨcoe : ∀ w, Ψ w = Eφ w := fun _ => rfl
  have hy₀Ψ : y₀ ∈ Ψ.source :=
    ⟨hEφd.mem_toOpenPartialHomeomorph_source hEd hn, hyW₀⟩
  -- the inverse is smooth on the target
  have hψ : ∀ z ∈ Ψ.target, ContDiffAt ℝ ∞ Ψ.symm z := by
    intro z hz
    have hs : Ψ.symm z ∈ Ψ.source := Ψ.map_target hz
    obtain ⟨⟨hs1, ⟨B, hB⟩⟩, -⟩ := hs.2
    have hd : DifferentiableAt ℝ Eφ (Ψ.symm z) :=
      (hEφ.contDiffAt (hU₁.mem_nhds hs1)).differentiableAt (by simp)
    exact Ψ.contDiffAt_symm hz (hB ▸ hd.hasFDerivAt) (hEφ.contDiffAt (hU₁.mem_nhds hs1))
  -- the consistency set on `M`
  set Gs : Set M := (e.source ∩ e ⁻¹' Ψ.source) ∩ O
  have hGs : IsOpen Gs :=
    ((continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      Ψ.open_source).inter hO
  obtain ⟨G', hG', hG'eq⟩ := R.isEmbedding.isInducing.isOpen_iff.1 hGs
  set U : Set R.Y := ((R.F.chart j).source ∩ R.F.chart j ⁻¹' Ψ.target) ∩ G'
  have hU : IsOpen U :=
    ((R.F.chart j).continuousOn.isOpen_inter_preimage (R.F.chart j).open_source
      Ψ.open_target).inter hG'
  -- the key identity: on `Gs`, `Ψ (e x) = chart j (emb x)`
  have hkey : ∀ x ∈ Gs, Ψ (e x) = R.F.chart j (R.emb x) := by
    intro x hx
    have hxs : x ∈ e.source := hx.1.1
    have hw : e x ∈ U₁ ∩ range (𝓡∂ 2) :=
      ⟨hx.1.2.2.1.1, extChartAt_target_subset_range x₀ (e.map_source hxs)⟩
    rw [hΨcoe, hEφeq hw]
    exact congrArg (fun y => R.F.chart j (R.emb y)) (e.left_inv hxs)
  have hx₀Gs : x₀ ∈ Gs := ⟨⟨mem_extChartAt_source x₀, hy₀Ψ⟩, hj⟩
  refine ⟨U, hU, ⟨⟨hj, ?_⟩, ?_⟩, fun p => g (Ψ.symm (R.F.chart j p)), ?_, ?_⟩
  · show R.F.chart j (R.emb x₀) ∈ Ψ.target
    rw [← hkey x₀ hx₀Gs]; exact Ψ.map_source hy₀Ψ
  · show x₀ ∈ R.emb ⁻¹' G'
    rw [hG'eq]; exact hx₀Gs
  · intro p hp
    have hz : R.F.chart j p ∈ Ψ.target := hp.1.2
    have hs : Ψ.symm (R.F.chart j p) ∈ U₂ := (Ψ.map_target hz).2.2
    have h1 : ContDiffAt ℝ ∞ (g ∘ Ψ.symm) (R.F.chart j p) :=
      (hg.contDiffAt (hU₂.mem_nhds hs)).comp _ (hψ _ hz)
    have hch : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (R.F.chart j) p :=
      (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (R.F.chart_mem_atlas j))).contMDiffAt
        ((R.F.chart j).open_source.mem_nhds hp.1.1)
    exact h1.comp_contMDiffAt hch
  · intro x hx
    have hxG : x ∈ Gs := by rw [← hG'eq]; exact hx.2
    have hxs : x ∈ e.source := hxG.1.1
    show g (Ψ.symm (R.F.chart j (R.emb x))) = f x
    rw [← hkey x hxG, Ψ.left_inv hxG.1.2]
    have hw : e x ∈ U₂ ∩ range (𝓡∂ 2) :=
      ⟨hxG.1.2.2.2, extChartAt_target_subset_range x₀ (e.map_source hxs)⟩
    rw [hgeq hw]
    exact congrArg f (e.left_inv hxs)

end EnlargedConformalRealization

/-- **`SecondLemma7FunctionExtensionPremise` holds** (with `N = univ`): the local extensions of
`exists_local_extension` glued by a smooth partition of unity on `Y` subordinate to their
domains. -/
theorem secondLemma7FunctionExtensionPremise_holds (c : ι → RelativelyCompactSurfaceChart M)
    [Fintype ι] [CompactSpace M] [ConnectedSpace M] : SecondLemma7FunctionExtensionPremise c := by
  intro hA _ _ C₂ h₂ R hE
  have := isManifold_real_of_complex R.Y
  refine ⟨univ, isOpen_univ, subset_univ _, fun f hf => ?_⟩
  choose U hU hxU G hG hGf using fun x => R.exists_local_extension hE hf x
  have hcl : IsClosed (range R.emb) := (isCompact_range R.isEmbedding.continuous).isClosed
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) hcl U hU (by
    rintro _ ⟨x, rfl⟩; exact mem_iUnion.2 ⟨x, hxU x⟩)
  have hFs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun p => ∑ᶠ x, ρ x p • G x p) :=
    ρ.contMDiff_finsum_smul (fun x p hp => hG x p (hρ x hp))
  refine ⟨fun p => ∑ᶠ x, ρ x p • G x p, fun i => ?_, fun x => ?_⟩
  · have hsymm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (R.F.chart i).symm (R.F.chart i).target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (R.F.chart_mem_atlas i))
    have h := contMDiffOn_iff_contDiffOn.1 (hFs.comp_contMDiffOn hsymm)
    exact h.mono (fun z hz => hz.1)
  · have hterm : ∀ y, ρ y (R.emb x) • G y (R.emb x) = ρ y (R.emb x) • f x := by
      intro y
      by_cases h : ρ y (R.emb x) = 0
      · simp [h]
      · rw [hGf y x (hρ y (subset_tsupport _ h))]
    show ∑ᶠ y, ρ y (R.emb x) • G y (R.emb x) = f x
    rw [finsum_congr hterm, ← finsum_smul, ρ.sum_eq_one (mem_range_self x), one_smul]

/-- **`SecondLemma7ImmersionTransfer` from the comparison premise alone.** -/
theorem secondLemma7ImmersionTransfer_of_comparison {c : ι → RelativelyCompactSurfaceChart M}
    [Fintype ι] [CompactSpace M] [ConnectedSpace M] (hC : SecondLemma7ComparisonPremise c) :
    SecondLemma7ImmersionTransfer c :=
  secondLemma7ImmersionTransfer_of_function (secondLemma7FunctionExtensionPremise_holds c) hC

/-- **`SecondLemma7ChartPremise` from the comparison premise alone.** -/
theorem secondLemma7ChartPremise_of_comparison {c : ι → RelativelyCompactSurfaceChart M}
    [Fintype ι] [CompactSpace M] [ConnectedSpace M] (hC : SecondLemma7ComparisonPremise c) :
    SecondLemma7ChartPremise c :=
  secondLemma7ChartPremise_of_function (secondLemma7FunctionExtensionPremise_holds c) hC

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_contDiffOn_halfSpaceExtension
#print axioms PLaplaceGenus.EnlargedConformalRealization.exists_local_extension
#print axioms PLaplaceGenus.secondLemma7FunctionExtensionPremise_holds
#print axioms PLaplaceGenus.secondLemma7ImmersionTransfer_of_comparison
#print axioms PLaplaceGenus.secondLemma7ChartPremise_of_comparison
