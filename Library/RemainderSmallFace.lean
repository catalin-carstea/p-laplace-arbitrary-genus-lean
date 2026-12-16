import RemainderSmallInterior
import ScalarRecoveryMeasureFace

/-!
# Lemma 12, boundary part on `M`: reduction of `hν` to the flat faces

The boundary measure `ν = faceMeasure N s₁ s₂ ρ` is a finite sum of pushed densities on the flat
faces `y ↦ φₖ⁻¹(0, y)`.

* `lintegral_comp_sum_pushDensity_le` : `∫⁻ G d(∑ₖ (φₖ)_* (densₖ μ|Sₖ)) ≤ B ∑ₖ ∫⁻_{Sₖ} G ∘ φₖ dμ`
  when `densₖ ≤ B`.
* `exists_abs_faceDensity_le` : the face densities are bounded.
* `exists_lintegral_faceMeasure_le` : `∫⁻ G dν ≤ C · ∑ₖ ∫⁻_{faceₖ} G (faceMap k y) dy`.
* `faceL1 c h = ∑ₖ ∫⁻_{faceₖ} ‖h (faceMap k y)‖ dy` : the `L¹` norm along the faces.
* `tendsto_rpow_mul_integral_faceMeasure` : **`hν` from the boundary split.** If on `M`
  `ρ_k = A_k + B_k` (in the paper, `A_k = K_k a`, `B_k = K_k r_k` on `ψ(∂M)`), with
  `|k|^{2/D} ‖A_k‖_{L¹(faces)} → 0` and `‖B_k‖_{L¹(faces)} ≤ c L_k`, where
  `L_k / δ² → 0` (`L_k = ‖r_k‖_{L¹}` on the slices, the interior conclusion of Lemma 12), then
  `|k|^{2/D} ∫ |ρ_k| dν → 0`.
-/

open Set Filter Function MeasureTheory Complex Metric Bornology Matrix
open scoped Manifold Topology ENNReal ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

section Generic

variable {α X : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

theorem withDensity_restrict_le_smul (μ : Measure α) {S : Set α} (hS : MeasurableSet S)
    {r : α → ℝ} {B : ℝ} (hB : ∀ q ∈ S, r q ≤ B) :
    (μ.restrict S).withDensity (fun q => ENNReal.ofReal (r q)) ≤ ENNReal.ofReal B • μ.restrict S := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, ← setLIntegral_const]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  exact (ae_restrict_iff' hS).2 (Eventually.of_forall fun q hq => ENNReal.ofReal_le_ofReal (hB q hq))

theorem lintegral_comp_sum_pushDensity_le {κ : Type*} [Fintype κ] (μ : Measure α)
    (S : κ → Set α) (hS : ∀ k, MeasurableSet (S k)) (φ : κ → α → X)
    (hφ : ∀ k, ContinuousOn (φ k) (S k)) (dens : κ → α → ℝ) {B : ℝ}
    (hB : ∀ k, ∀ y ∈ S k, dens k y ≤ B) {G : X → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂(∑ k, pushDensityMeasure μ (S k) (φ k) (dens k)) ≤
      ENNReal.ofReal B * ∑ k, ∫⁻ y in S k, G (φ k y) ∂μ := by
  rw [lintegral_finsetSum_measure, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  unfold pushDensityMeasure
  rw [lintegral_map' hG.aemeasurable (aemeasurable_pushDensity (hS k) (hφ k) _)]
  calc ∫⁻ y, G (φ k y) ∂((μ.restrict (S k)).withDensity fun q => ENNReal.ofReal (dens k q))
      ≤ ∫⁻ y, G (φ k y) ∂(ENNReal.ofReal B • μ.restrict (S k)) :=
        lintegral_mono' (withDensity_restrict_le_smul μ (hS k) (hB k)) le_rfl
    _ = ENNReal.ofReal B * ∫⁻ y in S k, G (φ k y) ∂μ := lintegral_smul_measure _ _

end Generic

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

include hc in
/-- **The face densities are bounded.** -/
theorem exists_abs_faceDensity_le [CompactSpace M] (N : SurfaceConductivityDensity c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) :
    ∃ B : ℝ, ∀ k, ∀ y ∈ faceSet c k, |faceDensity N s₁ s₂ ρ k y| ≤ B := by
  have hm : Continuous (fun p : Mat₂ × Covector => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hcur : ∀ k, ∀ {f : M → ℝ}, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f →
      ContinuousOn (fun p => (N.coeff k p *ᵥ surfaceChartCovector f (c k) p) 0)
        (c k).coordinateClosure := fun k _ hf =>
    (continuous_apply (0 : Fin 2)).comp_continuousOn (hm.comp_continuousOn
      ((N.continuousOn k).prodMk (surfaceChartCovector_continuousOn _ hf (c k) (hc k))))
  have hX : ∀ k, ∃ C, ∀ p ∈ (c k).coordinateClosure,
      ‖(N.coeff k p *ᵥ surfaceChartCovector s₁ (c k) p) 0 -
        (N.coeff k p *ᵥ surfaceChartCovector s₂ (c k) p) 0‖ ≤ C := fun k =>
    (c k).isCompact_coordinateClosure.exists_bound_of_continuousOn
      ((hcur k hs₁).sub (hcur k hs₂))
  choose C hC using hX
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun k y _ => (IsEmpty.false (faceMap c k y)).elim⟩
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hs₁.continuous.continuousOn
  set m := s₁ x₀
  have hm0 : 0 < m := hs₁pos x₀
  refine ⟨m⁻¹ * ∑ k, |C k|, fun k y hy => ?_⟩
  have hp := face_mem_coordinateClosure (c := c) k hy
  set x := faceMap c k y
  have hρ : |ρ k x| ≤ 1 := abs_le.2 ⟨by linarith [ρ.nonneg k x], ρ.le_one k x⟩
  have hs : |1 / s₁ x| ≤ m⁻¹ := by
    rw [abs_of_pos (by have := hs₁pos x; positivity), one_div]
    exact inv_anti₀ hm0 (hx₀ (mem_univ x))
  have hCk : ‖(N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
        surfaceChartCovector s₁ (c k) (chartProductCoordinates.symm (0, y))) 0 -
      (N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
        surfaceChartCovector s₂ (c k) (chartProductCoordinates.symm (0, y))) 0‖ ≤
      ∑ j, |C j| :=
    (hC k _ hp).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)))
  rw [Real.norm_eq_abs] at hCk
  unfold faceDensity
  rw [abs_neg, abs_mul, abs_mul]
  calc |ρ k x| * (|1 / s₁ x| * |_|) ≤ 1 * (m⁻¹ * ∑ j, |C j|) := by
        gcongr
    _ = m⁻¹ * ∑ k, |C k| := one_mul _

variable [MeasurableSpace M] [BorelSpace M]

include hc in
/-- **The face comparison.** -/
theorem exists_lintegral_faceMeasure_le [CompactSpace M] (N : SurfaceConductivityDensity c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ G : M → ℝ≥0∞, Measurable G →
      ∫⁻ x, G x ∂(faceMeasure N s₁ s₂ ρ) ≤ C * ∑ k, ∫⁻ y in faceSet c k, G (faceMap c k y) := by
  obtain ⟨B, hB⟩ := exists_abs_faceDensity_le hc N hs₁ hs₂ hs₁pos ρ
  refine ⟨2 * ENNReal.ofReal B, ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top,
    fun G hG => ?_⟩
  unfold faceMeasure facePlus faceMinus
  rw [lintegral_add_measure, two_mul, add_mul]
  exact add_le_add
    (lintegral_comp_sum_pushDensity_le volume _ (fun k => measurableSet_faceSet k) _
      (fun k => continuousOn_faceMap k) _ (fun k y hy => (le_abs_self _).trans (hB k y hy)) hG)
    (lintegral_comp_sum_pushDensity_le volume _ (fun k => measurableSet_faceSet k) _
      (fun k => continuousOn_faceMap k) _ (fun k y hy => (neg_le_abs _).trans (hB k y hy)) hG)

/-- The `L¹` norm along the flat faces. -/
def faceL1 (c : ι → RelativelyCompactSurfaceChart M) (h : M → ℂ) : ℝ≥0∞ :=
  ∑ k, ∫⁻ y in faceSet c k, ‖h (faceMap c k y)‖ₑ

theorem faceL1_add_le {f g : M → ℂ} (hf : Measurable f) :
    faceL1 c (fun x => f x + g x) ≤ faceL1 c f + faceL1 c g := by
  unfold faceL1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hfm : AEMeasurable (fun y => ‖f (faceMap c k y)‖ₑ) (volume.restrict (faceSet c k)) :=
    (hf.comp_aemeasurable ((continuousOn_faceMap k).aemeasurable
      (measurableSet_faceSet k))).eNorm
  rw [← lintegral_add_left' hfm]
  exact lintegral_mono fun y => eNorm_add_le _ _

include hc in
/-- **`hν` from the boundary split** (`eq:small`, boundary part). -/
theorem tendsto_rpow_mul_integral_faceMeasure [CompactSpace M] (N : SurfaceConductivityDensity c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (ρp : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    {ρ A B : ℂ → M → ℂ} (hsplit : ∀ᶠ k in cobounded ℂ, ∀ x, ρ k x = A k x + B k x)
    (hρm : ∀ᶠ k in cobounded ℂ, Measurable (ρ k)) (hAm : ∀ᶠ k in cobounded ℂ, Measurable (A k))
    {D : ℝ} {L : ℂ → ℝ} (hL0 : ∀ k, 0 ≤ L k)
    (hL : Tendsto (fun k : ℂ => L k / (‖k‖ ^ (-1 / D)) ^ 2) (cobounded ℂ) (𝓝 0))
    {cB : ℝ} (hcB : 0 ≤ cB) (hB : ∀ᶠ k in cobounded ℂ, faceL1 c (B k) ≤ ENNReal.ofReal (cB * L k))
    (hAfin : ∀ᶠ k in cobounded ℂ, faceL1 c (A k) ≠ ⊤)
    (hA : Tendsto (fun k : ℂ => ‖k‖ ^ (2 / D) * (faceL1 c (A k)).toReal) (cobounded ℂ) (𝓝 0)) :
    Tendsto (fun k : ℂ => ‖k‖ ^ (2 / D) * ∫ x, ‖ρ k x‖ ∂(faceMeasure N s₁ s₂ ρp))
      (cobounded ℂ) (𝓝 0) := by
  obtain ⟨Cν, hCν, hcmp⟩ := exists_lintegral_faceMeasure_le hc N hs₁ hs₂ hs₁pos ρp
  have hLk : Tendsto (fun k : ℂ => ‖k‖ ^ (2 / D) * L k) (cobounded ℂ) (𝓝 0) :=
    tendsto_rpow_mul_of_le_div_sq (C := 1) hL0 (Eventually.of_forall fun k => by simp) hL
  have hlim : Tendsto (fun k : ℂ => Cν.toReal * (‖k‖ ^ (2 / D) * (faceL1 c (A k)).toReal +
      cB * (‖k‖ ^ (2 / D) * L k))) (cobounded ℂ) (𝓝 0) := by
    simpa using (hA.add (hLk.const_mul cB)).const_mul Cν.toReal
  refine squeeze_zero' (Eventually.of_forall fun k =>
    mul_nonneg (by positivity) (integral_nonneg fun x => norm_nonneg _)) ?_ hlim
  filter_upwards [hsplit, hρm, hAm, hB, hAfin] with k hk hkm hkA hkB hkf
  have hpos : 0 ≤ ‖k‖ ^ (2 / D) := by positivity
  have h1 : ∫ x, ‖ρ k x‖ ∂(faceMeasure N s₁ s₂ ρp) ≤
      (∫⁻ x, ‖ρ k x‖ₑ ∂(faceMeasure N s₁ s₂ ρp)).toReal := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
    congr 1
    refine lintegral_congr fun x => ?_
    rw [norm_norm, ofReal_norm]
  have h2 : ∫⁻ x, ‖ρ k x‖ₑ ∂(faceMeasure N s₁ s₂ ρp) ≤
      Cν * (faceL1 c (A k) + ENNReal.ofReal (cB * L k)) := by
    refine (hcmp _ hkm.eNorm).trans ?_
    gcongr
    have e : (fun x => ρ k x) = fun x => A k x + B k x := funext hk
    calc ∑ j, ∫⁻ y in faceSet c j, ‖ρ k (faceMap c j y)‖ₑ = faceL1 c (fun x => ρ k x) := rfl
      _ = faceL1 c (fun x => A k x + B k x) := by rw [e]
      _ ≤ faceL1 c (A k) + faceL1 c (B k) := faceL1_add_le hkA
      _ ≤ _ := by gcongr
  have hfin : Cν * (faceL1 c (A k) + ENNReal.ofReal (cB * L k)) ≠ ⊤ :=
    ENNReal.mul_ne_top hCν (ENNReal.add_ne_top.2 ⟨hkf, ENNReal.ofReal_ne_top⟩)
  have h3 := (h1.trans (ENNReal.toReal_mono hfin h2))
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hkf ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hcB (hL0 k))] at h3
  calc ‖k‖ ^ (2 / D) * ∫ x, ‖ρ k x‖ ∂(faceMeasure N s₁ s₂ ρp)
      ≤ ‖k‖ ^ (2 / D) * (Cν.toReal * ((faceL1 c (A k)).toReal + cB * L k)) :=
        mul_le_mul_of_nonneg_left h3 hpos
    _ = Cν.toReal * (‖k‖ ^ (2 / D) * (faceL1 c (A k)).toReal + cB * (‖k‖ ^ (2 / D) * L k)) := by
        ring

end PLaplaceGenus

#print axioms PLaplaceGenus.lintegral_comp_sum_pushDensity_le
#print axioms PLaplaceGenus.exists_abs_faceDensity_le
#print axioms PLaplaceGenus.exists_lintegral_faceMeasure_le
#print axioms PLaplaceGenus.tendsto_rpow_mul_integral_faceMeasure
