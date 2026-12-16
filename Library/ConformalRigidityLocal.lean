import ConformalRigidityHolo

/-!
# Conformal rigidity: local chart bookkeeping

* `cr_coordinates_symm` : on the closed half ball of a trimmed chart the inverse
  coordinates land in the source and are inverted by the coordinates.
* `cr_exists_ball` : by continuity of `Φ` at a fixed point `x`, a small coordinate
  ball around `x` is carried by `Φ` into the source with coordinates in a given
  open set.
* `cr_eventuallyEq_id_of_reading` : if the isothermal reading of `Φ` is the
  identity on the closed half of a coordinate ball, `Φ` is the identity near the
  center.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]

/-- Inverse coordinates on the closed half ball of a trimmed chart. -/
theorem cr_coordinates_symm (d : RelativelyCompactSurfaceChart M) {y : ChartPlane}
    (hy : y ∈ ball d.center.val d.radius) (hy0 : 0 ≤ y 0) :
    d.coordinates.symm y ∈ d.source ∧ d.coordinates (d.coordinates.symm y) = y := by
  have hy' : y ∈ d.coordinates '' d.source := by
    rw [d.coordinates_image_source]; exact ⟨hy, hy0⟩
  obtain ⟨m, hm, rfl⟩ := hy'
  rw [d.chart.extend_left_inv (d.source_subset hm)]
  exact ⟨hm, rfl⟩

/-- Coordinates of points of the chart lie on the closed half plane. -/
theorem cr_coordinates_nonneg (d : RelativelyCompactSurfaceChart M) (m : M) :
    0 ≤ d.coordinates m 0 :=
  (d.chart m).property

/-- Coordinates of the source lie in the trimming ball. -/
theorem cr_coordinates_mem_ball (d : RelativelyCompactSurfaceChart M) {m : M}
    (hm : m ∈ d.source) : d.coordinates m ∈ ball d.center.val d.radius := by
  have h : d.coordinates m ∈ d.coordinates '' d.source := mem_image_of_mem _ hm
  rw [d.coordinates_image_source] at h
  exact h.1

/-- **Choice of a small coordinate ball.** -/
theorem cr_exists_ball (d : RelativelyCompactSurfaceChart M) {Φ : M → M} (hΦ : Continuous Φ)
    {x : M} (hx : x ∈ d.source) (hΦx : Φ x = x) {U : Set ChartPlane} (hU : IsOpen U)
    (hxU : d.coordinates x ∈ U) :
    ∃ t > 0, ball (d.coordinates x) t ⊆ U ∩ ball d.center.val d.radius ∧
      ∀ y ∈ ball (d.coordinates x) t,
        Φ (d.coordinates.symm y) ∈ d.source ∧ d.coordinates (Φ (d.coordinates.symm y)) ∈ U := by
  have hxc : x ∈ d.chart.source := d.source_subset hx
  set q := d.coordinates x
  have hO : IsOpen (d.source ∩ d.coordinates ⁻¹' U) :=
    (d.chart.continuousOn_extend (I := 𝓡∂ 2)).mono
      (by rw [d.chart.extend_source]; exact d.source_subset)
      |>.isOpen_inter_preimage d.isOpen_source hU
  have hg : ContinuousAt (Φ ∘ d.coordinates.symm) q :=
    hΦ.continuousAt.comp (d.chart.continuousAt_extend_symm hxc)
  have hgq : (Φ ∘ d.coordinates.symm) q = x := by
    simp only [Function.comp_apply, q]
    rw [d.chart.extend_left_inv hxc, hΦx]
  have hmem : (Φ ∘ d.coordinates.symm) ⁻¹' (d.source ∩ d.coordinates ⁻¹' U) ∈ 𝓝 q :=
    hg.preimage_mem_nhds (hO.mem_nhds (by rw [hgq]; exact ⟨hx, hxU⟩))
  have hmem' : (Φ ∘ d.coordinates.symm) ⁻¹' (d.source ∩ d.coordinates ⁻¹' U) ∩
      (U ∩ ball d.center.val d.radius) ∈ 𝓝 q :=
    inter_mem hmem (inter_mem (hU.mem_nhds hxU)
      (isOpen_ball.mem_nhds (cr_coordinates_mem_ball d hx)))
  obtain ⟨t, ht, hsub⟩ := Metric.mem_nhds_iff.1 hmem'
  exact ⟨t, ht, fun y hy => (hsub hy).2, fun y hy => (hsub hy).1⟩

/-- **From the reading to the map.** If the isothermal reading of `Φ` fixes the
closed half of a coordinate ball around `x`, then `Φ` is the identity near `x`. -/
theorem cr_eventuallyEq_id_of_reading (d : RelativelyCompactSurfaceChart M) (e : ℂ ≃ₜ ℂ)
    {Φ : M → M} {x : M} (hx : x ∈ d.source) {t : ℝ} (ht : 0 < t)
    (hsrc : ∀ y ∈ ball (d.coordinates x) t, 0 ≤ y 0 → Φ (d.coordinates.symm y) ∈ d.source)
    (hF : ∀ y ∈ ball (d.coordinates x) t, 0 ≤ y 0 →
      crIsoReading d e Φ (e (chartComplexIso y)) = e (chartComplexIso y)) :
    Φ =ᶠ[𝓝 x] id := by
  have hxc : x ∈ d.chart.source := d.source_subset hx
  have hN : d.chart.source ∩ d.coordinates ⁻¹' ball (d.coordinates x) t ∈ 𝓝 x := by
    have h := (d.chart.continuousOn_extend (I := 𝓡∂ 2)).isOpen_inter_preimage
      (by rw [d.chart.extend_source]; exact d.chart.open_source)
      (isOpen_ball (x := d.coordinates x) (ε := t))
    rw [d.chart.extend_source] at h
    exact h.mem_nhds ⟨hxc, show d.coordinates x ∈ ball (d.coordinates x) t from mem_ball_self ht⟩
  filter_upwards [hN] with m hm
  set y := d.coordinates m with hy
  have hy0 : 0 ≤ y 0 := cr_coordinates_nonneg d m
  have hmy : d.coordinates.symm y = m := d.chart.extend_left_inv hm.1
  have hΦm := hsrc y hm.2 hy0
  rw [hmy] at hΦm
  have h := hF y hm.2 hy0
  simp only [crIsoReading, Homeomorph.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
    hmy] at h
  have h' : d.coordinates (Φ m) = y := chartComplexIso.injective (e.injective h)
  have := congrArg d.coordinates.symm h'
  rw [d.chart.extend_left_inv (d.source_subset hΦm), hmy] at this
  exact this

end PLaplaceGenus

#print axioms PLaplaceGenus.cr_coordinates_symm
#print axioms PLaplaceGenus.cr_exists_ball
#print axioms PLaplaceGenus.cr_eventuallyEq_id_of_reading
