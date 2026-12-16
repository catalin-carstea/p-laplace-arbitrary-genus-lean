import ConformalRigidityLocal
import ConformalRigidityArc
import SurfaceBoundaryIsothermalChart

/-!
# Conformal rigidity: the boundary step

At a boundary point `x`, a smooth isothermal coordinate of the normalized density
(`exists_smooth_isothermalChart_at_innerBoundary`) reads `Φ` as a map `F` that is
holomorphic on the interior side, `C¹` up to the boundary arc, and the identity on
the arc since `Φ` fixes the boundary. Hence `F - id` vanishes on the closed half
neighborhood (`cr_eqOn_zero_of_regular_arc`) and `Φ` is the identity near `x`
(`cr_eventuallyEq_id_of_boundary`).
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- **Boundary step.** -/
theorem cr_eventuallyEq_id_of_boundary (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) {Φ : M → M}
    (hΦ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ)
    (hconf : SurfaceConductivityDensity.ConformalPullbackEq c Φ C C)
    (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) {i : ι} {x : M}
    (hx : x ∈ (c i).innerSource) (hxB : x ∈ (𝓡∂ 2).boundary M) :
    Φ =ᶠ[𝓝 x] id := by
  let φ := chartComplexIso
  have hxs : x ∈ (c i).source := (c i).innerSource_subset_source hx
  have hxc : x ∈ (c i).chart.source := (c i).source_subset hxs
  set q := (c i).coordinates x with hq
  have hq0 : q 0 = 0 := (surfaceBoundaryPoint_iff_chart_zero (hc i) hxc).1 hxB
  obtain ⟨U, hUo, hqU, e, he1, he1', heS, hnorm⟩ :=
    (c i).exists_smooth_isothermalChart_at_innerBoundary (hc i) x hx hxB
      (A := fun y => normalizedDensity (C.coeff i y))
      (fun k l => hC.normalized_contDiffOn i k l)
      (fun y hy => (C.splitting i hy).2.2.1) (fun y hy => (C.splitting i hy).2.2.2)
  have hqU' : q ∈ U := hqU
  have he : Differentiable ℝ e := he1.differentiable (by norm_num)
  obtain ⟨t, ht, hsub, hmap⟩ := cr_exists_ball (c i) hΦ.continuous hxs (hfix x hxB) hUo hqU'
  -- the coordinate `Ψ = φ⁻¹ ∘ e⁻¹` as a homeomorphism
  let Ψh : ℂ ≃ₜ ChartPlane := e.symm.trans φ.symm.toHomeomorph
  let Ψ : ℂ → ChartPlane := Ψh
  have hΨdef : ∀ w, Ψ w = φ.symm (e.symm w) := fun _ => rfl
  have hΨe : ∀ y, Ψ (e (φ y)) = y := fun y => by
    simp only [hΨdef, Homeomorph.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  have heΨ : ∀ w, e (φ (Ψ w)) = w := fun w => by
    simp only [hΨdef, LinearIsometryEquiv.apply_symm_apply, Homeomorph.apply_symm_apply]
  have hΨc1 : ContDiff ℝ 1 Ψ := φ.symm.contDiff.comp he1'
  let V : Set ℂ := Ψ ⁻¹' ball q t
  let A : Set ℂ := Ψ ⁻¹' range (𝓡∂ 2)
  have hVo : IsOpen V := isOpen_ball.preimage Ψh.continuous
  have hVc : IsPreconnected V := by
    have hV : V = Ψh.symm '' ball q t := (congrFun Ψh.image_symm _).symm
    rw [hV]
    exact isPreconnected_ball.image _ Ψh.symm.continuous.continuousOn
  have hAc : IsClosed A := (𝓡∂ 2).isClosed_range.preimage Ψh.continuous
  have hAi : interior A = Ψ ⁻¹' {y | 0 < y 0} := by
    rw [← interior_range_modelWithCornersEuclideanHalfSpace 2]
    exact (Ψh.preimage_interior _).symm
  have hAm : ∀ w, w ∈ A ↔ 0 ≤ Ψ w 0 := fun w => by
    change Ψ w ∈ range (𝓡∂ 2) ↔ _
    rw [range_modelWithCornersEuclideanHalfSpace]; rfl
  let F := crIsoReading (c i) e Φ
  let H : ℂ → ℂ := fun w => F w - w
  -- on the boundary arc the reading is the identity
  have hzero : ∀ y ∈ ball q t, y 0 = 0 → F (e (φ y)) = e (φ y) := by
    intro y hy hy0
    obtain ⟨hm, hmy⟩ := cr_coordinates_symm (c i) (hsub hy).2 hy0.ge
    have hmB : (c i).coordinates.symm y ∈ (𝓡∂ 2).boundary M := by
      apply (surfaceBoundaryPoint_iff_chart_zero (hc i) ((c i).source_subset hm)).2
      change (c i).coordinates ((c i).coordinates.symm y) 0 = 0
      rw [hmy]; exact hy0
    change e (φ ((c i).coordinates (Φ ((c i).coordinates.symm (φ.symm (e.symm (e (φ y)))))))) =
      e (φ y)
    rw [Homeomorph.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, hfix _ hmB, hmy]
  -- holomorphy on the interior side
  have hcl : ∀ m ∈ (c i).source, (c i).coordinates m ∈ (c i).coordinateClosure :=
    fun m hm => mem_image_of_mem _ (subset_closure hm)
  have hhol : DifferentiableOn ℂ H (V ∩ interior A) := by
    rw [hAi]
    rintro w ⟨hw, hw0⟩
    have hwb : Ψ w ∈ ball (c i).center.val (c i).radius := (hsub hw).2
    have hyD : Ψ w ∈ ((c i).domain : Set ChartPlane) := ⟨hwb, hw0⟩
    rw [← (c i).coordinates_image_source_interior (hc i)] at hyD
    obtain ⟨p, ⟨hp, hpint⟩, hpy⟩ := hyD
    have hpy' : (c i).coordinates.symm (Ψ w) = p := by
      rw [← hpy]; exact (c i).chart.extend_left_inv ((c i).source_subset hp)
    obtain ⟨hΦp, hΦpU⟩ := hmap (Ψ w) hw
    rw [hpy'] at hΦp hΦpU
    have hw' : w = e (φ ((c i).coordinates p)) := by rw [hpy, heΨ]
    have hpU : (c i).coordinates p ∈ U := by rw [hpy]; exact (hsub hw).1
    have h₁ := hnorm ((c i).coordinates p) ⟨hpU, hcl p hp⟩
    have h₂ := hnorm ((c i).coordinates (Φ p)) ⟨hΦpU, hcl _ hΦp⟩
    have hd := cr_differentiableAt_isothermalReading C hΦ hconf (hc i) he hp hΦp hpint h₁ h₂
    rw [← hw'] at hd
    exact (hd.sub differentiableAt_id).differentiableWithinAt
  -- the `C¹` reading up to the arc
  let T : ChartPlane → ChartPlane := (c i).coordinates ∘ Φ ∘ (c i).coordinates.symm
  let B : Set ChartPlane := range (𝓡∂ 2) ∩ ball q t
  have hBu : UniqueDiffOn ℝ B := (𝓡∂ 2).uniqueDiffOn.inter isOpen_ball
  have hT : ContDiffOn ℝ 1 T B := by
    rintro y ⟨hyr, hy⟩
    have hy0 : 0 ≤ y 0 := by
      rw [range_modelWithCornersEuclideanHalfSpace] at hyr; exact hyr
    obtain ⟨hm, hmy⟩ := cr_coordinates_symm (c i) (hsub hy).2 hy0
    obtain ⟨hΦm, -⟩ := hmap y hy
    have h := ((contMDiffAt_iff_chartReading (n := 1) (hc i) (hc i) ((c i).source_subset hm)
      ((c i).source_subset hΦm)).1 (hΦ _)).2
    rw [hmy] at h
    exact h.mono inter_subset_left
  have hTU : MapsTo T B U := fun y hy => (hmap y hy.2).2
  let G : ChartPlane → ℂ := fun y => e (φ y)
  have hG : ContDiffOn ℝ ∞ G U := heS
  have hGd : ∀ y ∈ U, HasFDerivAt G (fderiv ℝ G y) y := fun y hy =>
    ((hG.contDiffAt (hUo.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hGc : ContinuousOn (fderiv ℝ G) U := hG.continuousOn_fderiv_of_isOpen hUo (by simp)
  have hTc : ContinuousOn (fderivWithin ℝ T B) B := hT.continuousOn_fderivWithin hBu le_rfl
  have hΨc : Continuous (fderiv ℝ Ψ) := hΨc1.continuous_fderiv (by norm_num)
  have hΨB : MapsTo Ψ (V ∩ A) B := fun w hw => ⟨hw.2, hw.1⟩
  let L : ℂ → ℂ →L[ℝ] ℂ := fun w =>
    (fderiv ℝ G (T (Ψ w))).comp ((fderivWithin ℝ T B (Ψ w)).comp (fderiv ℝ Ψ w)) -
      ContinuousLinearMap.id ℝ ℂ
  have hder : ∀ z ∈ V ∩ A, HasFDerivWithinAt H (L z) A z := by
    intro z hz
    have h1 : HasFDerivWithinAt T (fderivWithin ℝ T B (Ψ z)) B (Ψ z) :=
      (hT.differentiableOn (by norm_num) _ (hΨB hz)).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt Ψ (fderiv ℝ Ψ z) (V ∩ A) z :=
      ((hΨc1.differentiable (by norm_num)) z).hasFDerivAt.hasFDerivWithinAt
    have h3 := (hGd _ (hTU (hΨB hz))).comp_hasFDerivWithinAt z (h1.comp z h2 hΨB)
    have h4 := h3.sub (hasFDerivWithinAt_id z (V ∩ A))
    rw [inter_comm] at h4
    exact (hasFDerivWithinAt_inter (hVo.mem_nhds hz.1)).1 h4
  have hcont : ContinuousOn L (V ∩ A) := by
    have hTΨ : ContinuousOn (fun w => T (Ψ w)) (V ∩ A) :=
      hT.continuousOn.comp Ψh.continuous.continuousOn hΨB
    exact ((hGc.comp hTΨ fun w hw => hTU (hΨB hw)).clm_comp
      ((hTc.comp Ψh.continuous.continuousOn hΨB).clm_comp hΨc.continuousOn)).sub
        continuousOn_const
  have hclos : ∀ z ∈ V ∩ frontier A, z ∈ closure (V ∩ interior A) := by
    rintro z ⟨hzV, hzF⟩
    have hzA : z ∈ A := hAc.frontier_subset hzF
    rw [hAi]
    have hset : V ∩ Ψ ⁻¹' {y | 0 < y 0} = Ψh ⁻¹' (ball q t ∩ {y | 0 < y 0}) := rfl
    rw [hset, ← Ψh.preimage_closure]
    change Ψ z ∈ closure (ball q t ∩ {y | 0 < y 0})
    have hy0 : 0 ≤ Ψ z 0 := (hAm z).1 hzA
    have hcon : Continuous (fun s : ℝ => Ψ z + s • (EuclideanSpace.single 0 1 : ChartPlane)) := by
      fun_prop
    have hlim : Tendsto (fun s : ℝ => Ψ z + s • (EuclideanSpace.single 0 1 : ChartPlane))
        (𝓝[>] 0) (𝓝 (Ψ z)) := by
      simpa using (hcon.tendsto 0).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, hlim (isOpen_ball.mem_nhds hzV)] with s hs hsb
    refine ⟨hsb, ?_⟩
    have hs' : (0 : ℝ) < s := hs
    change 0 < (Ψ z + s • (EuclideanSpace.single 0 1 : ChartPlane)) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true,
      smul_eq_mul, mul_one]
    linarith
  have hHz : ∀ y ∈ ball q t, y 0 = 0 → H (e (φ y)) = 0 := fun y hy h0 => by
    simp only [H]; rw [hzero y hy h0, sub_self]
  have harc : ∀ z ∈ V ∩ frontier A, H z = 0 ∧ ∃ (γ : ℝ → ℂ) (v : ℂ), γ 0 = z ∧
      HasDerivAt γ v 0 ∧ v ≠ 0 ∧ (∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ A ∧ H (γ s) = 0) := by
    rintro z ⟨hzV, hzF⟩
    rw [hAc.frontier_eq, hAi] at hzF
    obtain ⟨hzA, hzI⟩ := hzF
    have hy0 : Ψ z 0 = 0 := le_antisymm (not_lt.1 hzI) ((hAm z).1 hzA)
    refine ⟨by have h := hHz (Ψ z) hzV hy0; rwa [heΨ] at h, ?_⟩
    let v₀ : ChartPlane := EuclideanSpace.single 1 1
    let γ : ℝ → ℂ := fun s => e (φ (Ψ z + s • v₀))
    have hγ0 : γ 0 = z := by simp only [γ, zero_smul, add_zero, heΨ]
    have hDe : HasFDerivAt e (fderiv ℝ e (φ (Ψ z))) (φ (Ψ z)) := (he _).hasFDerivAt
    have haff : HasDerivAt (fun s : ℝ => Ψ z + s • v₀) v₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add (Ψ z)
    have h1 : HasFDerivAt (fun y' => e (φ y'))
        ((fderiv ℝ e (φ (Ψ z))).comp (φ.toContinuousLinearEquiv : ChartPlane →L[ℝ] ℂ)) (Ψ z) :=
      hDe.comp (Ψ z) φ.toContinuousLinearEquiv.hasFDerivAt
    have hγd : HasDerivAt γ (fderiv ℝ e (φ (Ψ z)) (φ v₀)) 0 :=
      h1.comp_hasDerivAt_of_eq (0 : ℝ) haff (by simp)
    refine ⟨γ, _, hγ0, hγd, ?_, ?_⟩
    · have hinv : (fderiv ℝ e.symm (e (φ (Ψ z)))).comp (fderiv ℝ e (φ (Ψ z))) =
          ContinuousLinearMap.id ℝ ℂ := by
        have h := ((he1'.differentiable (by norm_num)) (e (φ (Ψ z)))).hasFDerivAt.comp
          (φ (Ψ z)) hDe
        have h' : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℝ ℂ) (φ (Ψ z)) := by
          have hid : (e.symm ∘ e) = id := funext e.symm_apply_apply
          rw [hid]; exact hasFDerivAt_id _
        exact h.unique h'
      intro hv
      have h := congrArg (fderiv ℝ e.symm (e (φ (Ψ z)))) hv
      rw [← ContinuousLinearMap.comp_apply, hinv, map_zero] at h
      have hv₀ : v₀ = 0 := φ.map_eq_zero_iff.1 h
      have h1' := congrArg (fun v : ChartPlane => v 1) hv₀
      simp [v₀] at h1'
    · have hcon : Continuous (fun s : ℝ => Ψ z + s • v₀) := by fun_prop
      have hball : ∀ᶠ s in 𝓝 (0 : ℝ), Ψ z + s • v₀ ∈ ball q t :=
        hcon.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by
          simp only [zero_smul, add_zero]; exact hzV))
      filter_upwards [hball] with s hs
      have hs0 : (Ψ z + s • v₀) 0 = 0 := by
        simp only [v₀, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
        simp [hy0]
      refine ⟨(hAm _).2 ?_, hHz _ hs hs0⟩
      simp only [γ, hΨe, hs0, le_refl]
  have hex : ∃ z ∈ V, z ∉ A := by
    let y : ChartPlane := q - (t / 2) • EuclideanSpace.single 0 1
    refine ⟨e (φ y), ?_, ?_⟩
    · change Ψ (e (φ y)) ∈ ball q t
      rw [hΨe, mem_ball, dist_eq_norm]
      have hn : ‖(EuclideanSpace.single 0 1 : ChartPlane)‖ = 1 := by
        rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
      rw [show y - q = -((t / 2) • EuclideanSpace.single 0 1) by simp only [y]; abel, norm_neg,
        norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos ht)]
      linarith
    · rw [hAm, hΨe]
      simp only [y, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, ite_true,
        smul_eq_mul, mul_one, hq0, not_le]
      linarith
  have hEq := cr_eqOn_zero_of_regular_arc A V H L hAc hVo hVc hhol hder hcont hclos harc hex
  refine cr_eventuallyEq_id_of_reading (c i) e hxs ht (fun y hy _ => (hmap y hy).1) ?_
  intro y hy hy0
  have hw : e (φ y) ∈ V ∩ A := ⟨show Ψ (e (φ y)) ∈ ball q t by rw [hΨe]; exact hy,
    by rw [hAm, hΨe]; exact hy0⟩
  have h := hEq hw
  simp only [H, Pi.zero_apply, sub_eq_zero] at h
  exact h

end PLaplaceGenus

#print axioms PLaplaceGenus.cr_eventuallyEq_id_of_boundary
