import SurfaceAngularWindingSumOffZero
import Mathlib.Geometry.Manifold.SmoothApprox

noncomputable section

open Set Filter Function Metric
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

set_option maxHeartbeats 3000000 in
/-- Smooth a continuous field at a zero-free boundary while retaining it near
each interior zero. The straight-line homotopy stays nonzero wherever the
original field is nonzero. This permits Stokes with only continuous boundary
readings of the initial field. -/
theorem surfaceAngular_exists_smoothing_near_boundary
    (f : M → ℂ) (hcont : Continuous f)
    (hreg : ∀ x ∈ (𝓡∂ 2).interior M, f x ≠ 0 →
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f x)
    (hint : {x | f x = 0} ⊆ (𝓡∂ 2).interior M) :
    ∃ g : M → ℂ, Continuous g ∧
      (∀ x, g x ≠ 0 → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 g x) ∧
      (∀ x, g x = 0 ↔ f x = 0) ∧
      (∀ x, f x = 0 → g =ᶠ[𝓝 x] f) ∧
      (∀ x, f x ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1, f x + t • (g x - f x) ≠ 0) := by
  let K : Set M := ((𝓡∂ 2).interior M)ᶜ
  let U : Set M := {x | f x ≠ 0}
  have hK : IsCompact K :=
    ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).isClosed_compl.isCompact
  have hKU : K ⊆ U := fun _ h hf => h (hint hf)
  have hU : IsOpen U := isOpen_ne.preimage hcont
  obtain ⟨χ, hχ, hχK, _, hχU, hχrange⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset (𝓡∂ 2) hU hKU
  have hχ0 (x : M) (hx : x ∉ tsupport χ) : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hex : ∃ a : ℝ, 0 < a ∧ ∀ x ∈ tsupport χ, a ≤ ‖f x‖ := by
    by_cases hne : (tsupport χ).Nonempty
    · obtain ⟨x, hx, hmin⟩ := (isClosed_tsupport χ).isCompact.exists_isMinOn hne
        hcont.norm.continuousOn
      exact ⟨‖f x‖, norm_pos_iff.mpr (hχU hx), fun y hy => hmin hy⟩
    · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩
  obtain ⟨a, ha, haχ⟩ := hex
  obtain ⟨v, hv, _⟩ := hcont.exists_contMDiff_approx (𝓡∂ 2) 2
    (ε := fun _ => a / 2) continuous_const (fun _ => by positivity)
  have hvreg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 (v : M → ℂ) := v.property
  let g (x : M) := f x + χ x • (v x - f x)
  have hg : Continuous g :=
    hcont.add (hχ.continuous.smul (hvreg.continuous.sub hcont))
  have hgsub (x : M) : g x - f x = χ x • (v x - f x) := by
    dsimp only [g]
    abel
  have hclose (x : M) (hx : f x ≠ 0) : ‖g x - f x‖ < ‖f x‖ := by
    rw [hgsub]
    by_cases hxs : x ∈ tsupport χ
    · have h := hv x
      rw [dist_eq_norm] at h
      have hχabs : |χ x| ≤ 1 := by
        rw [abs_of_nonneg (hχrange x).1]
        exact (hχrange x).2
      calc
        ‖χ x • (v x - f x)‖ = |χ x| * ‖v x - f x‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖v x - f x‖ := by nlinarith [norm_nonneg (v x - f x)]
        _ < ‖f x‖ := by linarith [haχ x hxs]
    · simpa only [hχ0 x hxs, zero_smul, norm_zero] using norm_pos_iff.mpr hx
  have hnear (x : M) (hx : f x = 0) : g =ᶠ[𝓝 x] f := by
    have hxs : x ∉ tsupport χ := fun h => hχU h hx
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxs] with y hy
    simp only [g, hχ0 y hy, zero_smul, add_zero]
  have hsegment (x : M) (hx : f x ≠ 0) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      f x + t • (g x - f x) ≠ 0 := by
    intro he
    have he' : f x = -(t • (g x - f x)) := eq_neg_of_add_eq_zero_left he
    have hh := congrArg norm he'
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hh
    have hle : t * ‖g x - f x‖ ≤ ‖g x - f x‖ :=
      mul_le_of_le_one_left (norm_nonneg _) ht.2
    exact (not_lt_of_ge (hh ▸ hle)) (hclose x hx)
  have hzero (x : M) : g x = 0 ↔ f x = 0 := by
    constructor
    · intro hx
      by_contra hf
      have h := hsegment x hf 1 (by simp)
      apply h
      simp [hx]
    · intro hf
      exact ((hnear x hf).eq_of_nhds).trans hf
  refine ⟨g, hg, ?_, hzero, hnear, hsegment⟩
  intro x hx
  by_cases hxI : x ∈ (𝓡∂ 2).interior M
  · have hfreg := hreg x hxI ((hzero x).ne.mp hx)
    have hχreg : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 χ x := (hχ x).of_le (by simp)
    exact hfreg.add (hχreg.smul (hvreg.contMDiffAt.sub hfreg))
  · have hnearχ := mem_nhdsSet_iff_forall.mp hχK x hxI
    have hEq : g =ᶠ[𝓝 x] v := by
      filter_upwards [hnearχ] with y hy
      simp [g, hy]
    exact hvreg.contMDiffAt.congr_of_eventuallyEq hEq

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceAngular_exists_smoothing_near_boundary
