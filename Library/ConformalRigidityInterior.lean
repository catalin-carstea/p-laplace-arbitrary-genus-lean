import ConformalRigidityLocal

/-!
# Conformal rigidity: the interior step

At an interior point `x` in the closure of the set where `Φ` is locally the
identity, an interior isothermal coordinate of the normalized density makes the
reading of `Φ` holomorphic on a connected neighborhood. It is the identity on a
nonempty open subset, hence everywhere there by the identity theorem, so `Φ` is
the identity near `x` (`cr_eventuallyEq_id_of_interior`).
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

omit [T2Space M] in
/-- **Interior step.** -/
theorem cr_eventuallyEq_id_of_interior (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) {Φ : M → M}
    (hΦ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ)
    (hconf : SurfaceConductivityDensity.ConformalPullbackEq c Φ C C) {i : ι} {x : M}
    (hx : x ∈ (c i).source) (hint : x ∈ (𝓡∂ 2).interior M) (hΦx : Φ x = x)
    (hS : ∀ U ∈ 𝓝 x, ∃ y ∈ U, Φ =ᶠ[𝓝 y] id) :
    Φ =ᶠ[𝓝 x] id := by
  let φ := chartComplexIso
  set q := (c i).coordinates x with hq
  have hqD : q ∈ ((c i).domain : Set ChartPlane) := by
    rw [← (c i).coordinates_image_source_interior (hc i)]
    exact mem_image_of_mem _ ⟨hx, hint⟩
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 (c i).domain.isOpen q hqD
  have hdomC := (c i).domain_subset_coordinateClosure (hc i)
  obtain ⟨s, hs, e, he, -, hnorm⟩ := exists_planar_smooth_isothermal
    (A := fun y => normalizedDensity (C.coeff i y)) hr
    (fun k l => (hC.normalized_contDiffOn i k l).mono (hrD.trans hdomC))
    (fun y hy => (C.splitting i (hdomC (hrD hy))).2.2.1)
    (fun y hy => (C.splitting i (hdomC (hrD hy))).2.2.2)
  obtain ⟨t, ht, hsub, hmap⟩ := cr_exists_ball (c i) hΦ.continuous hx hΦx
    (isOpen_ball (x := q) (ε := min r s)) (mem_ball_self (lt_min hr hs))
  have htr : ball q t ⊆ ball q r := fun y hy =>
    ball_subset_ball (min_le_left r s) (hsub hy).1
  have hts : ∀ y ∈ ball q (min r s), y ∈ ball q s := fun y hy =>
    ball_subset_ball (min_le_right r s) hy
  have htD : ball q t ⊆ ((c i).domain : Set ChartPlane) := htr.trans hrD
  let Ψ : ℂ → ChartPlane := fun w => φ.symm (e.symm w)
  have hΨ : Continuous Ψ := φ.symm.continuous.comp e.symm.continuous
  have hΨe : ∀ y, Ψ (e (φ y)) = y := fun y => by
    simp only [Ψ, Homeomorph.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  have heΨ : ∀ w, e (φ (Ψ w)) = w := fun w => by
    simp only [Ψ, LinearIsometryEquiv.apply_symm_apply, Homeomorph.apply_symm_apply]
  let V : Set ℂ := Ψ ⁻¹' ball q t
  have hVo : IsOpen V := isOpen_ball.preimage hΨ
  have hVc : IsPreconnected V := by
    have hV : V = (fun y => e (φ y)) '' ball q t := by
      ext w
      constructor
      · intro hw; exact ⟨Ψ w, hw, heΨ w⟩
      · rintro ⟨y, hy, rfl⟩
        change Ψ (e (φ y)) ∈ ball q t
        rw [hΨe]; exact hy
    rw [hV]
    exact (isPreconnected_ball).image _
      ((e.continuous.comp φ.continuous).continuousOn)
  let F := crIsoReading (c i) e Φ
  have hdiff : DifferentiableOn ℂ F V := by
    intro w hw
    have hyD := htD hw
    rw [← (c i).coordinates_image_source_interior (hc i)] at hyD
    obtain ⟨p, ⟨hp, hpint⟩, hpy⟩ := hyD
    have hpy' : (c i).coordinates.symm (Ψ w) = p := by
      rw [← hpy]; exact (c i).chart.extend_left_inv ((c i).source_subset hp)
    obtain ⟨hΦp, hΦpU⟩ := hmap (Ψ w) hw
    rw [hpy'] at hΦp hΦpU
    have hw' : w = e (φ ((c i).coordinates p)) := by rw [hpy, heΨ]
    have h₁ := hnorm ((c i).coordinates p) (hts _ (hsub (hpy ▸ hw)).1)
    have h₂ := hnorm ((c i).coordinates (Φ p)) (hts _ hΦpU)
    have hd := cr_differentiableAt_isothermalReading C hΦ hconf (hc i) he hp hΦp hpint h₁ h₂
    rw [hw']
    exact hd.differentiableWithinAt
  have hana := hdiff.analyticOnNhd hVo
  have hN : (c i).chart.source ∩ (c i).coordinates ⁻¹' ball q t ∈ 𝓝 x := by
    have h := ((c i).chart.continuousOn_extend (I := 𝓡∂ 2)).isOpen_inter_preimage
      (by rw [(c i).chart.extend_source]; exact (c i).chart.open_source)
      (isOpen_ball (x := q) (ε := t))
    rw [(c i).chart.extend_source] at h
    exact h.mem_nhds ⟨(c i).source_subset hx, show q ∈ ball q t from mem_ball_self ht⟩
  obtain ⟨y₀, ⟨hy₀c, hy₀t⟩, hy₀⟩ := hS _ hN
  set w₀ := e (φ ((c i).coordinates y₀)) with hw₀
  have hw₀V : w₀ ∈ V := by
    change Ψ w₀ ∈ ball q t
    rw [hw₀, hΨe]; exact hy₀t
  have hΨw₀ : Ψ w₀ = (c i).coordinates y₀ := by rw [hw₀, hΨe]
  have hk : ContinuousAt (fun w => (c i).coordinates.symm (Ψ w)) w₀ := by
    have h1 := (c i).chart.continuousAt_extend_symm (I := 𝓡∂ 2) hy₀c
    rw [← hΨw₀] at h1
    exact h1.comp hΨ.continuousAt
  have hkw₀ : (c i).coordinates.symm (Ψ w₀) = y₀ := by
    rw [hΨw₀]; exact (c i).chart.extend_left_inv hy₀c
  have hfix : {m | Φ m = id m} ∈ 𝓝 ((c i).coordinates.symm (Ψ w₀)) := by
    rw [hkw₀]; exact hy₀
  have hev : F =ᶠ[𝓝 w₀] id := by
    filter_upwards [hk.preimage_mem_nhds hfix, hVo.mem_nhds hw₀V] with w hw hwV
    have hy0 : 0 ≤ Ψ w 0 := by
      have h := htD hwV
      exact le_of_lt h.2
    have hcs := (cr_coordinates_symm (c i) (hsub hwV).2 hy0).2
    change e (φ ((c i).coordinates (Φ ((c i).coordinates.symm (Ψ w))))) = w
    rw [show Φ ((c i).coordinates.symm (Ψ w)) = (c i).coordinates.symm (Ψ w) from hw, hcs,
      heΨ]
  have heq := hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id hVc hw₀V hev
  refine cr_eventuallyEq_id_of_reading (c i) e hx ht (fun y hy _ => (hmap y hy).1) ?_
  intro y hy _
  exact heq (show Ψ (e (φ y)) ∈ ball q t by rw [hΨe]; exact hy)

end PLaplaceGenus

#print axioms PLaplaceGenus.cr_eventuallyEq_id_of_interior
