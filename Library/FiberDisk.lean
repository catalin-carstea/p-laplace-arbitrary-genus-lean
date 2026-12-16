import FiberDiskMeasure
import GaussianLocalizationSurfaceFiber
import ConformalInterior
import PhaseGoodPointsHol
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Fiber disks at regular interior points

Let `f : M → ℂ` be holomorphic on the conformal interior `X` of a determinant-one density `N`,
and let `x ∈ M°` be a point whose derivative in the isothermal chart `Φ = chartAt ℂ x` does not
vanish. With `c₀ = f x` and `F = (f - c₀)^D`, the local inverse `L` of `H = f ∘ Φ⁻¹ - c₀` near
`Φ x` gives the disk map `φ = Φ⁻¹ ∘ L` with `F ∘ φ = w^D`; the change of variables of
`FiberDiskMeasure.lean` gives the density
`J w = ∑ₖ ρₖ(φ w) √det gₖ(xₖ(φ w)) |det D(ι ∘ xₖ ∘ φ)(w)|` against the bulk measure.

* `exists_surfaceFiberPointDisk` : **the fiber disk at a regular interior point**, with
  positive density at the center.
-/

open Set Filter Metric MeasureTheory Function
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

/-- Chart changes are `C¹` at coordinates of interior points. -/
theorem contDiffAt_coordinates_comp_symm (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {i j : ι} {m : M} (hmi : m ∈ (c i).source) (hint : m ∈ (𝓡∂ 2).interior M)
    (hmj : m ∈ (c j).chart.source) :
    ContDiffAt ℝ 1 ((c j).coordinates ∘ (c i).coordinates.symm) ((c i).coordinates m) := by
  have h := (𝓡∂ 2).contDiffWithinAt_extendCoordChange'
    (IsManifold.subset_maximalAtlas (n := ∞) (hc i))
    (IsManifold.subset_maximalAtlas (n := ∞) (hc j)) ((c i).source_subset hmi) hmj
  have hdom := sr_coordinates_mem_domain (hc i) hmi hint
  have hpos : (c i).coordinates m ∈ interior (range (𝓡∂ 2)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hdom.2
  exact (h.contDiffAt (mem_interior_iff_mem_nhds.1 hpos)).of_le (by simp)

variable [MeasurableSpace M] [BorelSpace M]

/-- **The fiber disk at a regular interior point.** `f` is holomorphic on the conformal interior
of `N`, `x ∈ M°` has nonzero derivative in every isothermal chart, and `F = (f - f x)^D`. The
partition `ρ` is subordinate to the chart sources. -/
theorem exists_surfaceFiberPointDisk (hA : OrientedSurfaceCover c) (N : InteriorConformalDensity c)
    (g : SurfaceMetricInCharts c) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate fun i => (c i).source) {f : M → ℂ}
    (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : ConformalInterior hA N => f y.val))
    {c₀ : ℂ} (D : ℕ) {x : M} (hx : x ∈ (𝓡∂ 2).interior M) (hfx : f x = c₀)
    (hreg : ∀ Φ ∈ atlas ℂ (ConformalInterior hA N), ConformalInterior.mk x hx ∈ Φ.source →
      deriv ((fun y : ConformalInterior hA N => f y.val) ∘ Φ.symm)
        (Φ (ConformalInterior.mk x hx)) ≠ 0) :
    ∃ d : SurfaceFiberPointDisk (bulkMeasure g ρ) (fun z => (f z - c₀) ^ D) D x, 0 < d.J 0 := by
  classical
  have hc := hA.mem_atlas
  set x' : ConformalInterior hA N := ConformalInterior.mk x hx
  set Φ := chartAt ℂ x'
  have hΦ : Φ ∈ atlas ℂ (ConformalInterior hA N) := chart_mem_atlas ℂ x'
  have hx'Φ : x' ∈ Φ.source := mem_chart_source ℂ x'
  set Dt := ConformalInterior.chartData hA N x'
  set i₀ := Dt.idx
  -- the chart in surface coordinates
  have hΦapply : ∀ y : ConformalInterior hA N,
      Φ y = Dt.map (chartComplexIso ((c i₀).coordinates y.val)) := fun y => rfl
  have hΦsrc : ∀ y : ConformalInterior hA N, y ∈ Φ.source → y.val ∈ Dt.chartSource := by
    intro y hy
    have : Φ.source = ConformalInterior.val ⁻¹' Dt.chartSource :=
      ConformalInterior.isothermalChart_source hA N Dt ⟨x'⟩
    rw [this] at hy
    exact hy
  -- facts at points of the chart target
  have htgt : ∀ z ∈ Φ.target, (Φ.symm z).val ∈ Dt.chartSource ∧
      Dt.map (chartComplexIso ((c i₀).coordinates (Φ.symm z).val)) = z := by
    intro z hz
    exact ⟨hΦsrc _ (Φ.map_target hz), by rw [← hΦapply, Φ.right_inv hz]⟩
  have htgt' : ∀ z ∈ Φ.target,
      (c i₀).coordinates.symm (chartComplexIso.symm (Dt.map.symm z)) = (Φ.symm z).val := by
    intro z hz
    obtain ⟨hs, he⟩ := htgt z hz
    conv_lhs => rw [← he, Homeomorph.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    exact coordinates_left_inv' (c i₀) hs.1.1
  -- the holomorphic reading `H`
  set H : ℂ → ℂ := fun z => f (Φ.symm z).val - c₀
  have hHd : DifferentiableOn ℂ H Φ.target :=
    (differentiableOn_chart_symm hf hΦ).sub_const c₀
  have hHc : ContDiffOn ℂ ⊤ H Φ.target := hHd.contDiffOn Φ.open_target
  set z₀ := Φ x'
  have hz₀ : z₀ ∈ Φ.target := Φ.map_source hx'Φ
  have hH0 : H z₀ = 0 := by
    simp only [H, z₀, Φ.left_inv hx'Φ, x', ConformalInterior.val_mk, hfx, sub_self]
  have hderivH : ∀ z, deriv H z = deriv ((fun y : ConformalInterior hA N => f y.val) ∘ Φ.symm) z :=
    fun z => deriv_sub_const (f := (fun y : ConformalInterior hA N => f y.val) ∘ Φ.symm) c₀
  have hd0 : deriv H z₀ ≠ 0 := by rw [hderivH]; exact hreg Φ hΦ hx'Φ
  have hstrictAt : ∀ z ∈ Φ.target, HasStrictDerivAt H (deriv H z) z := fun z hz =>
    (hHc.contDiffAt (Φ.open_target.mem_nhds hz)).hasStrictDerivAt
      ((hHd.differentiableAt (Φ.open_target.mem_nhds hz)).hasDerivAt) (by simp)
  have hstrict := (hstrictAt z₀ hz₀).hasStrictFDerivAt_equiv hd0
  set P := hstrict.toOpenPartialHomeomorph H
  have hPcoe : (P : ℂ → ℂ) = H := hstrict.toOpenPartialHomeomorph_coe
  have hz₀P : z₀ ∈ P.source := hstrict.mem_toOpenPartialHomeomorph_source
  -- the open set where the inverse is good
  set Q : Set ℂ := Φ.target ∩ deriv H ⁻¹' {0}ᶜ
  have hQ : IsOpen Q :=
    (hHc.continuousOn_deriv_of_isOpen Φ.open_target (by simp)).isOpen_inter_preimage
      Φ.open_target isOpen_compl_singleton
  set O : Set ℂ := P.target ∩ P.symm ⁻¹' Q
  have hO : IsOpen O := P.continuousOn_symm.isOpen_inter_preimage P.open_target hQ
  have hP0 : P z₀ = 0 := by rw [hPcoe]; exact hH0
  have hPs0 : P.symm 0 = z₀ := by rw [← hP0, P.left_inv hz₀P]
  have h0O : (0 : ℂ) ∈ O := by
    refine ⟨?_, ?_⟩
    · rw [← hP0]; exact P.map_source hz₀P
    · show P.symm 0 ∈ Q
      rw [hPs0]; exact ⟨hz₀, hd0⟩
  obtain ⟨R, hR, hRO⟩ := Metric.isOpen_iff.1 hO 0 h0O
  set L := P.symm
  have hLO : ∀ w ∈ ball (0 : ℂ) R, w ∈ P.target ∧ L w ∈ Φ.target ∧ deriv H (L w) ≠ 0 :=
    fun w hw => ⟨(hRO hw).1, (hRO hw).2.1, (hRO hw).2.2⟩
  have hPL : ∀ w ∈ ball (0 : ℂ) R, H (L w) = w := by
    intro w hw
    rw [← hPcoe]; exact P.right_inv (hLO w hw).1
  have hLd : ∀ w ∈ ball (0 : ℂ) R, HasStrictDerivAt L (deriv H (L w))⁻¹ w := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hLO w hw
    refine P.hasStrictDerivAt_symm h1 h3 ?_
    rw [hPcoe]; exact hstrictAt _ h2
  have hLC : ContDiffOn ℝ 1 L (ball 0 R) :=
    ((DifferentiableOn.contDiffOn (n := 1) (fun w hw =>
      (hLd w hw).hasDerivAt.differentiableAt.differentiableWithinAt) isOpen_ball)).restrict_scalars ℝ
  have hLcont : ContinuousOn L (ball 0 R) := hLC.continuousOn
  have hL0 : L 0 = z₀ := hPs0
  -- the disk map
  set φ₀ : ℂ → M := fun w => (Φ.symm (L w)).val
  set φ : ℂ → M := (ball (0 : ℂ) R).piecewise φ₀ fun _ => x
  have hφeq : ∀ w ∈ ball (0 : ℂ) R, φ w = (Φ.symm (L w)).val := fun w hw =>
    piecewise_eq_of_mem _ _ _ hw
  have hφ0 : φ 0 = x := by
    rw [hφeq 0 (mem_ball_self hR), hL0, Φ.left_inv hx'Φ]; rfl
  have hφ₀c : ContinuousOn φ₀ (ball 0 R) :=
    ConformalInterior.continuous_val.comp_continuousOn
      (Φ.continuousOn_symm.comp hLcont fun w hw => (hLO w hw).2.1)
  have hφc : ContinuousOn φ (ball 0 R) := hφ₀c.congr fun w hw => hφeq w hw
  have hφm : Measurable φ :=
    ContinuousOn.measurable_piecewise hφ₀c continuousOn_const measurableSet_ball
  have hφint : ∀ w, φ w ∈ (𝓡∂ 2).interior M := by
    intro w
    by_cases hw : w ∈ ball (0 : ℂ) R
    · rw [hφeq w hw]; exact ConformalInterior.val_mem_interior _
    · rw [show φ w = x from piecewise_eq_of_notMem _ _ _ hw]; exact hx
  have hφsrc : ∀ w ∈ ball (0 : ℂ) R, φ w ∈ Dt.chartSource := fun w hw => by
    rw [hφeq w hw]; exact (htgt _ (hLO w hw).2.1).1
  have hφinj : InjOn φ (ball 0 R) := by
    intro w hw w' hw' h
    rw [hφeq w hw, hφeq w' hw'] at h
    have h2 : Φ.symm (L w) = Φ.symm (L w') := Subtype.ext h
    have h3 : L w = L w' := Φ.symm.injOn (hLO w hw).2.1 (hLO w' hw').2.1 h2
    rw [← hPL w hw, ← hPL w' hw', h3]
  have hopenimg : ∀ V ⊆ ball (0 : ℂ) R, IsOpen V → IsOpen (φ '' V) := by
    intro V hV hVo
    have h1 : IsOpen (L '' V) :=
      P.isOpen_image_symm_of_subset_target hVo fun w hw => (hLO w (hV hw)).1
    have h2 : IsOpen (Φ.symm '' (L '' V)) :=
      Φ.isOpen_image_symm_of_subset_target h1 (by
        rintro _ ⟨w, hw, rfl⟩; exact (hLO w (hV hw)).2.1)
    have h3 := ConformalInterior.isOpenEmbedding_val.isOpenMap _ h2
    have heq : φ '' V = ConformalInterior.val '' (Φ.symm '' (L '' V)) := by
      rw [image_image, image_image]
      exact image_congr fun w hw => hφeq w (hV hw)
    rw [heq]; exact h3
  -- the surface readings of the disk map
  set G : ι → ℂ → ℂ := fun k w => chartComplexIso ((c k).coordinates (φ w))
  have hGsmooth : ∀ k, ∀ w ∈ ball (0 : ℂ) R, φ w ∈ (c k).source → ContDiffAt ℝ 1 (G k) w := by
    intro k w hw hws
    have hev : (⇑chartComplexIso ∘ (⇑(c k).coordinates ∘ ⇑(c i₀).coordinates.symm) ∘
        ⇑chartComplexIso.symm ∘ ⇑Dt.map.symm ∘ L) =ᶠ[𝓝 w] G k := by
      filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
      simp only [G, Function.comp_apply, htgt' _ (hLO w' hw').2.1, hφeq w' hw']
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev.symm
    have hm := hφsrc w hw
    have hT := contDiffAt_coordinates_comp_symm hc hm.1.1 hm.1.2 ((c k).source_subset hws)
    have hpt : chartComplexIso.symm (Dt.map.symm (L w)) = (c i₀).coordinates (φ w) := by
      have h1 : Dt.map.symm (L w) = chartComplexIso ((c i₀).coordinates (Φ.symm (L w)).val) :=
        (Homeomorph.symm_apply_eq _).2 (htgt _ (hLO w hw).2.1).2.symm
      rw [h1, LinearIsometryEquiv.symm_apply_apply, hφeq w hw]
    have hT' : ContDiffAt ℝ 1 (⇑(c k).coordinates ∘ ⇑(c i₀).coordinates.symm)
        ((⇑chartComplexIso.symm ∘ ⇑Dt.map.symm ∘ L) w) := by
      simp only [Function.comp_apply]; rw [hpt]; exact hT
    exact chartComplexIso.contDiff.contDiffAt.comp w (hT'.comp w
      (chartComplexIso.symm.contDiff.contDiffAt.comp w (Dt.contDiff_symm.contDiffAt.comp w
        (hLC.contDiffAt (isOpen_ball.mem_nhds hw)))))
  set W : ι → Set ℂ := fun k => ball (0 : ℂ) R ∩ φ ⁻¹' (c k).source
  have hWo : ∀ k, IsOpen (W k) := fun k =>
    hφc.isOpen_inter_preimage isOpen_ball (c k).isOpen_source
  have hGC : ∀ k, ContDiffOn ℝ 1 (G k) (W k) := fun k w hw =>
    (hGsmooth k w hw.1 hw.2).contDiffWithinAt
  set G' : ι → ℂ → ℂ →L[ℝ] ℂ := fun k w => fderiv ℝ (G k) w
  have hG' : ∀ k, ∀ w ∈ ball (0 : ℂ) R, φ w ∈ (c k).source → HasFDerivAt (G k) (G' k w) w :=
    fun k w hw hws => ((hGsmooth k w hw hws).differentiableAt one_ne_zero).hasFDerivAt
  -- continuity of the chart densities
  have hJk : ∀ k, ContinuousOn (fiberChartJac g ρ φ G' k) (ball 0 R) := by
    intro k w hw
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hws : φ w ∈ (c k).source
    · refine ContinuousOn.continuousAt ?_ ((hWo k).mem_nhds ⟨hw, hws⟩)
      have hφW : ContinuousOn φ (W k) := hφc.mono inter_subset_left
      have h1 : ContinuousOn (fun w => ρ k (φ w)) (W k) :=
        (ρ k).property.continuous.comp_continuousOn hφW
      have hxk : ContinuousOn (fun w => (c k).coordinates (φ w)) (W k) :=
        (IsothermalChartData.coordinates_continuousOn (c k)).comp hφW
          (fun w hw => (c k).source_subset hw.2)
      have h2 : ContinuousOn (fun w => refDensity g k ((c k).coordinates (φ w))) (W k) :=
        (continuousOn_refDensity g k).comp hxk (fun w hw =>
          (c k).domain_subset_coordinateClosure (hc k)
            (sr_coordinates_mem_domain (hc k) hw.2 (hφint w)))
      have h3 : ContinuousOn (fun w => |(G' k w).det|) (W k) :=
        (ContinuousLinearMap.continuous_det.comp_continuousOn
          ((hGC k).continuousOn_fderiv_of_isOpen (hWo k) le_rfl)).abs
      exact (h1.mul h2).mul h3
    · have hnt : φ w ∉ tsupport (ρ k) := fun h => hws (hρ k h)
      have hopen : IsOpen (ball 0 R ∩ φ ⁻¹' (tsupport (ρ k))ᶜ) :=
        hφc.isOpen_inter_preimage isOpen_ball (isClosed_tsupport _).isOpen_compl
      have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 w] fiberChartJac g ρ φ G' k := by
        filter_upwards [hopen.mem_nhds ⟨hw, hnt⟩] with w' hw'
        simp [fiberChartJac, image_eq_zero_of_notMem_tsupport hw'.2]
      exact continuousAt_const.congr hev
  -- positivity of the density at the center
  have hJ0 : 0 < fiberJac g ρ φ G' 0 := by
    obtain ⟨k, hk⟩ := ρ.exists_pos_of_mem (mem_univ x)
    have hxk : x ∈ (c k).source := hρ k (subset_tsupport _ hk.ne')
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
    have hφ0s : φ 0 ∈ (c k).source := by rw [hφ0]; exact hxk
    have hGd := (hGsmooth k 0 h0 hφ0s).differentiableAt one_ne_zero
    set K : ℂ → ℂ := H ∘ ⇑Dt.map ∘ ⇑chartComplexIso ∘
      (⇑(c i₀).coordinates ∘ ⇑(c k).coordinates.symm) ∘ ⇑chartComplexIso.symm
    have hKG : K ∘ G k =ᶠ[𝓝 0] id := by
      filter_upwards [(hWo k).mem_nhds ⟨h0, hφ0s⟩] with w hw
      have hw2 : φ w ∈ (c k).source := hw.2
      simp only [Function.comp_apply, K, G, LinearIsometryEquiv.symm_apply_apply,
        coordinates_left_inv' (c k) hw2, id]
      rw [hφeq w hw.1, (htgt _ (hLO w hw.1).2.1).2]
      exact hPL w hw.1
    have hxs : x ∈ Dt.chartSource := hφ0 ▸ hφsrc 0 h0
    have hT := contDiffAt_coordinates_comp_symm hc hxk hx ((c i₀).source_subset hxs.1.1)
    have e1 : chartComplexIso.symm (G k 0) = (c k).coordinates x := by
      simp only [G, hφ0, LinearIsometryEquiv.symm_apply_apply]
    have e2 : (⇑Dt.map ∘ ⇑chartComplexIso ∘ (⇑(c i₀).coordinates ∘ ⇑(c k).coordinates.symm) ∘
        ⇑chartComplexIso.symm) (G k 0) = z₀ := by
      simp only [Function.comp_apply, e1, coordinates_left_inv' (c k) hxk]
      rfl
    have hHz : DifferentiableAt ℝ H ((⇑Dt.map ∘ ⇑chartComplexIso ∘
        (⇑(c i₀).coordinates ∘ ⇑(c k).coordinates.symm) ∘ ⇑chartComplexIso.symm) (G k 0)) := by
      rw [e2]; exact (hHd.differentiableAt (Φ.open_target.mem_nhds hz₀)).restrictScalars ℝ
    have hT' : DifferentiableAt ℝ (⇑(c i₀).coordinates ∘ ⇑(c k).coordinates.symm)
        (chartComplexIso.symm (G k 0)) := by
      rw [e1]; exact hT.differentiableAt one_ne_zero
    have hKd : DifferentiableAt ℝ K (G k 0) :=
      hHz.comp _ ((Dt.contDiff_map.differentiable one_ne_zero _).comp _
        ((chartComplexIso.contDiff (n := 1).differentiable one_ne_zero _).comp _
          (hT'.comp _ (chartComplexIso.symm.contDiff (n := 1).differentiable one_ne_zero _))))
    have hcomp := hKd.hasFDerivAt.comp (0 : ℂ) hGd.hasFDerivAt
    have hid : HasFDerivAt (K ∘ G k) (ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hKG
    have huniq := hcomp.unique hid
    have hdet : (G' k 0).det ≠ 0 := by
      intro h0'
      have := congrArg ContinuousLinearMap.det huniq
      have e : ((fderiv ℝ K (G k 0)).comp (fderiv ℝ (G k) 0)).det =
          (fderiv ℝ K (G k 0)).det * (G' k 0).det := LinearMap.det_comp _ _
      have e' : (ContinuousLinearMap.id ℝ ℂ).det = 1 := LinearMap.det_id
      rw [e, e', h0', mul_zero] at this
      exact zero_ne_one this
    refine Finset.sum_pos' (fun k _ => fiberChartJac_nonneg g ρ φ G' k 0)
      ⟨k, Finset.mem_univ _, ?_⟩
    simp only [fiberChartJac, hφ0]
    exact mul_pos (mul_pos hk (refDensity_pos g ((c k).domain_subset_coordinateClosure (hc k)
      (sr_coordinates_mem_domain (hc k) hxk hx)))) (abs_pos.2 hdet)
  -- assembly
  have hr : 0 < R / 2 := half_pos hR
  have hcb : closedBall (0 : ℂ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (half_lt_self hR)
  refine ⟨⟨R / 2, hr, φ, fiberJac g ρ φ G', hφ0, hφc.mono hcb,
    fun V hV hVo => hopenimg V (hV.trans (ball_subset_closedBall.trans hcb)) hVo,
    fun w _ => hφint w, ?_, ?_, ?_⟩, hJ0⟩
  · intro w hw
    have hw' : w ∈ ball (0 : ℂ) R := ball_subset_closedBall.trans hcb hw
    show (f (φ w) - c₀) ^ D = w ^ D
    rw [hφeq w hw', show f (Φ.symm (L w)).val - c₀ = w from hPL w hw']
  · exact continuousOn_finsetSum Finset.univ fun k _ => (hJk k).mono hcb
  · intro s hs hsr h
    have hB : ball (0 : ℂ) s ⊆ ball 0 R :=
      ball_subset_ball (hsr.trans (half_le_self hR.le))
    exact setIntegral_image_bulkMeasure hc g ρ hρ hφm isOpen_ball (hφc.mono hB) (hφinj.mono hB)
      (fun V hV hVo => hopenimg V (hV.trans hB) hVo) (fun w _ => hφint w) (G := G) (G' := G')
      (fun k w _ _ => rfl) (fun k w hw hws => hG' k w (hB hw) hws)
      (fun k => ((hJk k).mono hB).aemeasurable measurableSet_ball) h

/-- **Fiber disks along a regular fiber.** For `p ∈ M°` with `f p ∉ f(∂M)` whose interior fiber
is regular in every isothermal chart (the hypothesis of `SurfaceCGOPhaseRegular`), every point of
the fiber `f⁻¹(f p)` carries a fiber disk for `F = (f - f p)^D`, with positive density at its
center. This is the input `d`, `hJ` of `nonempty_surfaceCGOAt_of_fiber`. -/
theorem exists_fiberDisks_of_regular (hA : OrientedSurfaceCover c)
    (N : InteriorConformalDensity c) (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate fun i => (c i).source)
    {f : M → ℂ} (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : ConformalInterior hA N => f y.val))
    {p : M}
    (hfib : ∀ q (hq : q ∈ (𝓡∂ 2).interior M), f q = f p →
      ∀ Φ ∈ atlas ℂ (ConformalInterior hA N), ConformalInterior.mk q hq ∈ Φ.source →
        deriv ((fun y : ConformalInterior hA N => f y.val) ∘ Φ.symm)
          (Φ (ConformalInterior.mk q hq)) ≠ 0)
    (hbd : f p ∉ f '' (𝓡∂ 2).boundary M) (D : ℕ) :
    ∃ d : ∀ x, f x = f p → SurfaceFiberPointDisk (bulkMeasure g ρ) (fun z => (f z - f p) ^ D) D x,
      ∀ x (hx : f x = f p), 0 < (d x hx).J 0 := by
  have hint : ∀ x, f x = f p → x ∈ (𝓡∂ 2).interior M := by
    intro x hx
    rw [← ModelWithCorners.compl_boundary]
    exact fun hb => hbd ⟨x, hb, hx⟩
  have h := fun x (hx : f x = f p) =>
    exists_surfaceFiberPointDisk hA N g ρ hρ hf D (hint x hx) hx (hfib x (hint x hx) hx)
  choose d hd using h
  exact ⟨d, hd⟩

/-- **Finiteness of a regular fiber** (input of the Lemma 4 amplitude): on a compact surface, the
fiber `f⁻¹(f p)` is finite under the hypotheses of `exists_fiberDisks_of_regular`. -/
theorem finite_fiber_of_regular [CompactSpace M] (hA : OrientedSurfaceCover c)
    (N : InteriorConformalDensity c) (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate fun i => (c i).source)
    {f : M → ℂ} (hfc : Continuous f)
    (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : ConformalInterior hA N => f y.val))
    {p : M}
    (hfib : ∀ q (hq : q ∈ (𝓡∂ 2).interior M), f q = f p →
      ∀ Φ ∈ atlas ℂ (ConformalInterior hA N), ConformalInterior.mk q hq ∈ Φ.source →
        deriv ((fun y : ConformalInterior hA N => f y.val) ∘ Φ.symm)
          (Φ (ConformalInterior.mk q hq)) ≠ 0)
    (hbd : f p ∉ f '' (𝓡∂ 2).boundary M) : {x | f x = f p}.Finite := by
  obtain ⟨d, -⟩ := exists_fiberDisks_of_regular hA N g ρ hρ hf hfib hbd 1
  have hiff : ∀ x, (f x - f p) ^ 1 = 0 ↔ f x = f p := fun x => by rw [pow_one, sub_eq_zero]
  have hF : Continuous fun x => (f x - f p) ^ 1 := (hfc.sub continuous_const).pow 1
  have h := finite_zeros_of_pointDisks (μ := bulkMeasure g ρ) (F := fun x => (f x - f p) ^ 1)
    one_ne_zero hF fun x hx => d x ((hiff x).1 hx)
  have hset : {x | (fun x => (f x - f p) ^ 1) x = 0} = {x | f x = f p} := by
    ext x; exact hiff x
  rwa [hset] at h

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffAt_coordinates_comp_symm
#print axioms PLaplaceGenus.exists_surfaceFiberPointDisk
#print axioms PLaplaceGenus.exists_fiberDisks_of_regular
#print axioms PLaplaceGenus.finite_fiber_of_regular
