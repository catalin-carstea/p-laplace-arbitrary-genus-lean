import Mathlib.Analysis.Calculus.MeanValue

namespace PLaplaceGenus

open Filter Set
open scoped Topology

/-- Joint continuity on a compact spatial set controls all derivative increments
within one time neighborhood of zero. -/
theorem exists_uniform_time_increment_bound
    {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    {K : Set X} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    {dv : ℝ × X → F} (hdvc : ContinuousOn dv (Icc (-r) r ×ˢ K))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ x ∈ K, ‖dv (t, x) - dv (0, x)‖ < ε := by
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  let S : Set (ℝ × X) := Icc (-r) r ×ˢ K
  let D (z : ℝ × X) := ‖dv z - dv (0, z.2)‖
  have hD : ContinuousOn D S :=
    (hdvc.sub (hdvc.comp (continuous_const.prodMk continuous_snd).continuousOn
      (fun _ hz => ⟨Ioo_subset_Icc_self h0, hz.2⟩))).norm
  have hn : D ⁻¹' Iio ε ∈ 𝓝ˢ[S] (({0} : Set ℝ) ×ˢ K) := by
    obtain ⟨U, hUopen, hU⟩ := continuousOn_iff'.mp hD (Iio ε) isOpen_Iio
    refine mem_nhdsSetWithin.mpr ⟨U, hUopen, ?_, ?_⟩
    · rintro ⟨t, x⟩ ⟨ht, hx⟩
      change t ∈ ({0} : Set ℝ) at ht
      simp only [mem_singleton_iff] at ht
      subst t
      have hm : (0, x) ∈ D ⁻¹' Iio ε ∩ S :=
        ⟨by simpa [D] using hε, ⟨Ioo_subset_Icc_self h0, hx⟩⟩
      rw [hU] at hm
      exact hm.1
    · rw [← hU]
      exact inter_subset_left
  obtain ⟨u, hu, hprod⟩ := generalized_tube_lemma_left isCompact_singleton hK hn
  rw [nhdsSetWithin_singleton, nhdsWithin_eq_nhds.2 (Icc_mem_nhds h0.1 h0.2)] at hu
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨δ, hδ, fun t ht x hx => hprod ⟨hball ?_, hx⟩⟩
  simpa [Metric.mem_ball, Real.dist_eq] using ht

/-- A jointly continuous time derivative on a compact spatial set gives a uniform
first-order remainder in the spatial variable. -/
theorem exists_uniform_time_derivative_remainder_bound
    {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set X} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    {v dv : ℝ × X → F} (hdvc : ContinuousOn dv (Icc (-r) r ×ˢ K))
    (hdv : ∀ x ∈ K, ∀ t ∈ Ioo (-r) r, HasDerivAt (fun s => v (s, x)) (dv (t, x)) t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ x ∈ K,
      ‖v (t, x) - v (0, x) - t • dv (0, x)‖ ≤ ε * |t| := by
  obtain ⟨d, hd, hbound⟩ := exists_uniform_time_increment_bound hK hr hdvc hε
  let δ := min r d
  have hδ : 0 < δ := lt_min hr hd
  refine ⟨δ, hδ, ?_⟩
  intro t ht x hx
  let f (s : ℝ) := v (s, x) - s • dv (0, x)
  have hderiv : ∀ s ∈ Ioo (-δ) δ,
      HasDerivWithinAt f (dv (s, x) - dv (0, x)) (Ioo (-δ) δ) s := by
    intro s hs
    have hs' : s ∈ Ioo (-r) r :=
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_left r d)) hs.1,
        hs.2.trans_le (min_le_left r d)⟩
    simpa [f, Pi.sub_def] using ((hdv x hx s hs').sub ((hasDerivAt_id s).smul_const (dv (0, x)))).hasDerivWithinAt
  have hb : ∀ s ∈ Ioo (-δ) δ, ‖dv (s, x) - dv (0, x)‖ ≤ ε :=
    fun s hs => (hbound s ((abs_lt.mpr hs).trans_le (min_le_right r d)) x hx).le
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hb
    (convex_Ioo (-δ) δ) (abs_lt.mp (show |(0 : ℝ)| < δ by simpa using hδ))
    (abs_lt.mp ht)
  simpa [f, sub_right_comm (v (t, x)), Real.norm_eq_abs] using hm

end PLaplaceGenus
