import SecondLemma7CompareReading
import SecondLemma7CompareAlg

/-!
# Lemma 7 for surface 2: the local comparison of `‖dv‖` with `|s du|_g`

Near every point of a closed chart core, one constant `C` gives
`‖dv‖ ≤ C |s du|_g ∘ R.emb` and `|s du|_g ∘ R.emb ≤ C ‖dv‖` for all smooth `v` and extensions `u`
(`EnlargedConformalRealization.exists_local_compare`).
-/

noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
set_option linter.unusedSectionVars false

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

namespace EnlargedConformalRealization

variable {c : ι → RelativelyCompactSurfaceChart M} {hA : OrientedSurfaceCover c}
  {Nd : InteriorConformalDensity c} (R : EnlargedConformalRealization hA Nd)

open HolChartFamily in
theorem exists_local_compare (hE : R.IsSmoothImmersion)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {N : Set R.Y} (hN : IsOpen N) (hMN : range R.emb ⊆ N) {s : R.Y → ℝ}
    (hs : ∀ i, ContDiffOn ℝ ∞ (R.F.chartRead s i) (R.F.openSlice N i)) (hs0 : ∀ p ∈ N, 0 < s p)
    {G : R.κ → ℂ → ℝ} {O : R.κ → Set ℂ} (hG : WeightLaw R.F G) (hO : ∀ i, IsOpen (O i))
    (hMO : ∀ i, R.F.coreSlice (range R.emb) i ⊆ O i) (hGc : ∀ i, ContinuousOn (G i) (O i))
    (hG0 : ∀ i, ∀ z ∈ O i, 0 < G i z) (k : ι) {q₀ : EuclideanSpace ℝ (Fin 2)}
    (hq₀ : q₀ ∈ (c k).coordinateClosure) :
    ∃ C : ℝ, ∀ᶠ q in 𝓝[(c k).coordinateClosure] q₀, ∀ v : M → ℝ,
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v → ∀ u : R.Y → ℝ, ChartSmoothOn R.F N u →
        (∀ x, u (R.emb x) = v x) →
        ‖surfaceChartCovector v (c k) q‖ ≤
            C * R.F.weightedFieldNorm s u G (R.emb ((c k).coordinates.symm q)) ∧
          R.F.weightedFieldNorm s u G (R.emb ((c k).coordinates.symm q)) ≤
            C * ‖surfaceChartCovector v (c k) q‖ := by
  classical
  set K := (c k).coordinateClosure with hKdef
  obtain ⟨x₀, hx₀cl, rfl⟩ := hq₀
  have hx₀ : x₀ ∈ (c k).chart.source := (c k).compact_closure_source.2 hx₀cl
  have hcov : R.F.covers (range R.emb) := fun p hp =>
    R.setting.hF (interior_subset (R.setting.hΩK (R.setting.hMΩ hp)))
  obtain ⟨j, hjmem⟩ := mem_iUnion.1 (hcov (mem_range_self x₀))
  obtain ⟨w₀, hw₀, hw₀e⟩ := hjmem
  have hw₀t : w₀ ∈ (R.F.chart j).target := R.F.core_subset_target j (interior_subset hw₀)
  have hj : R.emb x₀ ∈ (R.F.chart j).source := hw₀e ▸ (R.F.chart j).map_target hw₀t
  obtain ⟨hgC, hgI⟩ := R.embReading_props hE k (hc k) hx₀ hj
  set g := fun q => R.F.chart j (R.emb ((c k).coordinates.symm q)) with hgdef
  set q₀ := (c k).coordinates x₀ with hq₀def
  have hsx : (c k).coordinates.symm q₀ = x₀ := (c k).chart.extend_left_inv hx₀
  have hg0 : g q₀ = w₀ := by
    simp only [hgdef, hsx, ← hw₀e, (R.F.chart j).right_inv hw₀t]
  have hq₀r : q₀ ∈ range (𝓡∂ 2) := (c k).chart.extend_target_subset_range
    (((c k).chart.extend (𝓡∂ 2)).map_source (by simpa using hx₀))
  have hKr : K ⊆ range (𝓡∂ 2) := fun q hq =>
    (c k).chart.extend_target_subset_range ((c k).coordinateClosure_subset_extendedTarget hq)
  set D := fderivWithin ℝ g (range (𝓡∂ 2)) with hDdef
  have hDc : ContinuousWithinAt D (range (𝓡∂ 2)) q₀ :=
    (hgC.fderivWithin_right (m := 0) (𝓡∂ 2).uniqueDiffOn (by simp) hq₀r).continuousWithinAt
  have hdiff : ∀ᶠ q in 𝓝[range (𝓡∂ 2)] q₀, DifferentiableWithinAt ℝ g (range (𝓡∂ 2)) q := by
    have h := (hgC.of_le (m := 1) (by simp)).eventually (by simp)
    rw [insert_eq_of_mem hq₀r] at h
    exact h.mono fun q hq => hq.differentiableWithinAt one_ne_zero
  obtain ⟨e₀, he₀⟩ := hgI
  have hinvc : ContinuousWithinAt (fun q => (D q).inverse) (range (𝓡∂ 2)) q₀ := by
    have h := (contDiffAt_map_inverse (n := 0) e₀).continuousAt
    rw [he₀] at h
    exact h.comp_continuousWithinAt hDc
  have hopen : ∀ᶠ q in 𝓝[range (𝓡∂ 2)] q₀,
      D q ∈ range ContinuousLinearEquiv.toContinuousLinearMap :=
    hDc.eventually_mem (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e₀, he₀⟩)
  have hB1 : ∀ᶠ q in 𝓝[range (𝓡∂ 2)] q₀, ‖D q‖ < ‖D q₀‖ + 1 :=
    hDc.norm (Iio_mem_nhds (lt_add_one _))
  have hB2 : ∀ᶠ q in 𝓝[range (𝓡∂ 2)] q₀, ‖(D q).inverse‖ < ‖(D q₀).inverse‖ + 1 :=
    hinvc.norm (Iio_mem_nhds (lt_add_one _))
  -- the point `w₀` of chart `j`
  have hw₀N : w₀ ∈ R.F.openSlice N j := ⟨hw₀t, by
    show (R.F.chart j).symm w₀ ∈ N
    rw [hw₀e]; exact hMN (mem_range_self _)⟩
  have hw₀O : w₀ ∈ O j := hMO j ⟨interior_subset hw₀, by
    show (R.F.chart j).symm w₀ ∈ range R.emb
    rw [hw₀e]; exact mem_range_self _⟩
  have hsc : ContinuousAt (R.F.chartRead s j) w₀ :=
    (hs j).continuousOn.continuousAt ((isOpen_openSlice hN j).mem_nhds hw₀N)
  have hGw : ContinuousAt (G j) w₀ := (hGc j).continuousAt ((hO j).mem_nhds hw₀O)
  set σ₀ := R.F.chartRead s j w₀ with hσ₀def
  have hσ₀ : 0 < σ₀ := hs0 _ hw₀N.2
  set γ₀ := G j w₀ with hγ₀def
  have hγ₀ : 0 < γ₀ := hG0 j w₀ hw₀O
  have hV : {z | z ∈ R.F.openSlice N j ∧ z ∈ interior (R.F.core j) ∧
      σ₀ / 2 < R.F.chartRead s j z ∧ R.F.chartRead s j z < σ₀ + 1 ∧
      γ₀ / 2 < G j z ∧ G j z < γ₀ + 1} ∈ 𝓝 w₀ := by
    filter_upwards [(isOpen_openSlice hN j).mem_nhds hw₀N, isOpen_interior.mem_nhds hw₀,
      hsc (Ioi_mem_nhds (half_lt_self hσ₀)), hsc (Iio_mem_nhds (lt_add_one σ₀)),
      hGw (Ioi_mem_nhds (half_lt_self hγ₀)), hGw (Iio_mem_nhds (lt_add_one γ₀))]
      with z h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hVg : ∀ᶠ q in 𝓝[range (𝓡∂ 2)] q₀, g q ∈ {z | z ∈ R.F.openSlice N j ∧
      z ∈ interior (R.F.core j) ∧ σ₀ / 2 < R.F.chartRead s j z ∧
      R.F.chartRead s j z < σ₀ + 1 ∧ γ₀ / 2 < G j z ∧ G j z < γ₀ + 1} :=
    hgC.continuousWithinAt (by rw [hg0]; exact hV)
  -- the reading neighbourhood
  have hcont : ContinuousAt (fun q => R.emb ((c k).coordinates.symm q)) q₀ := by
    have h1 := (c k).chart.continuousAt_extend_symm (I := 𝓡∂ 2) hx₀
    have h2 : ContinuousAt R.emb ((c k).coordinates.symm q₀) := by
      rw [hsx]; exact R.isEmbedding.continuous.continuousAt
    exact h2.comp h1
  have hsrc : ∀ᶠ q in 𝓝 q₀, ∀ᶠ q' in 𝓝 q,
      R.emb ((c k).coordinates.symm q') ∈ (R.F.chart j).source := by
    refine Filter.Eventually.eventually_nhds (hcont.preimage_mem_nhds ?_)
    rw [hsx]; exact (R.F.chart j).open_source.mem_nhds hj
  -- the constants
  set B1 := ‖D q₀‖ + 1
  set B2 := ‖(D q₀).inverse‖ + 1
  set C₁ := 4 * B1 * Real.exp ((1 / 2) * Real.log (γ₀ + 1)) / (σ₀ / 2)
  set C₂ := (σ₀ + 1) * (2 * B2) * Real.exp (-(1 / 2) * Real.log (γ₀ / 2))
  refine ⟨max C₁ C₂, ?_⟩
  have hle : 𝓝[K] q₀ ≤ 𝓝[range (𝓡∂ 2)] q₀ := nhdsWithin_mono _ hKr
  filter_upwards [self_mem_nhdsWithin, hle hdiff, hle hopen, hle hB1, hle hB2, hle hVg,
    nhdsWithin_le_nhds hsrc] with q hqK hqd hqo hq1 hq2 hqV hqs
  intro v hv u hu huv
  obtain ⟨eq, heq⟩ := hqo
  obtain ⟨hzN, hzc, hzs1, hzs2, hzG1, hzG2⟩ := hqV
  have hqsrc : R.emb ((c k).coordinates.symm q) ∈ (R.F.chart j).source := hqs.self_of_nhds
  have hzsymm : (R.F.chart j).symm (g q) = R.emb ((c k).coordinates.symm q) :=
    (R.F.chart j).left_inv hqsrc
  have hzX : g q ∈ R.F.coreSlice (range R.emb) j := ⟨interior_subset hzc, by
    show (R.F.chart j).symm (g q) ∈ range R.emb
    rw [hzsymm]; exact mem_range_self _⟩
  have hW := HolChartFamily.weightedFieldNorm_reading (s := s) hN hMN hcov hu hG hMO hG0 hzX
  rw [hzsymm] at hW
  rw [hW]
  unfold fieldWeightReading conductivityFieldRaw
  -- the covector
  set fR := R.F.chartRead u j with hfRdef
  have hC : DifferentiableAt ℝ (fun w => (fR w : ℂ)) (g q) :=
    ((hu j).differentiableOn (by simp)).differentiableAt ((isOpen_openSlice hN j).mem_nhds hzN)
  have hfR : DifferentiableAt ℝ fR (g q) := by
    have e : fR = fun w => ((fR w : ℂ)).re := by funext w; simp
    rw [e]; exact Complex.reCLM.differentiableAt.comp (g q) hC
  have hgq : HasFDerivWithinAt g (D q) K q := hqd.hasFDerivWithinAt.mono hKr
  have hcomp : HasFDerivWithinAt (fR ∘ g) ((fderiv ℝ fR (g q)).comp (D q)) K q :=
    hfR.hasFDerivAt.comp_hasFDerivWithinAt q hgq
  have heqv : (v ∘ (c k).coordinates.symm) =ᶠ[𝓝[K] q] fR ∘ g := by
    filter_upwards [nhdsWithin_le_nhds hqs] with q' hq'
    simp only [Function.comp_apply, hfRdef, HolChartFamily.chartRead, hgdef,
      (R.F.chart j).left_inv hq', huv]
  have hcv : HasFDerivWithinAt (v ∘ (c k).coordinates.symm)
      ((fderiv ℝ fR (g q)).comp (D q)) K q :=
    hcomp.congr_of_eventuallyEq heqv (heqv.eq_of_nhdsWithin hqK)
  rw [surfaceChartCovector_eq_fderivWithin hc hv k hqK,
    hcv.fderivWithin (uniqueDiffOn_coordinateClosure hc k q hqK)]
  have hinv : ∀ w, D q (eq.symm w) = w := fun w => by rw [← heq]; simp
  have hB2' : ‖(eq.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ B2 := by
    have : (D q).inverse = (eq.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      rw [← heq]; exact ContinuousLinearMap.inverse_equiv eq
    rw [← this]; exact hq2.le
  obtain ⟨h1, h2⟩ := compare_pointwise (L := fderiv ℝ fR (g q)) (D := D q) hinv
    (norm_dz_ofReal_le hfR) (compare_norm_le_four_dz hfR) (half_pos hσ₀) hzs1.le hzs2.le
    (half_pos hγ₀) hzG1.le hzG2.le hq1.le hB2'
  have hWn : 0 ≤ ‖((R.F.chartRead s j (g q) : ℝ) : ℂ) * dz (fun w => (fR w : ℂ)) (g q)‖ *
      Real.exp (-(1 / 2) * Real.log (G j (g q))) := by positivity
  constructor
  · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hWn)
  · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end EnlargedConformalRealization
end PLaplaceGenus

#print axioms PLaplaceGenus.EnlargedConformalRealization.exists_local_compare
