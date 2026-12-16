import RemainderSmallInterior
import SurfaceTransportDNIntegral

/-!
# Lemma 12, interior part on `M`: the slice comparison for a sum of pushed densities

`sliceComparison_sum_pushDensity` : for a measure `μ = ∑ₖ (φₖ)_* (densₖ dq|Dₖ)` on `M` (e.g. the
bulk measure `bulkMeasure g ρ`, with `φₖ = (c k).coordinates.symm`), if `densₖ ≤ B` on `Dₖ`, and
each `Dₖ` is covered by measurable pieces `A k i` on which the reading
`τ_{k,i} = chart_i ∘ ψ ∘ φₖ` (in real coordinates `ℂ ≅ ℝ²`) is injective, differentiable within
`A k i`, with `|det Dτ| ≥ κ₀ > 0`, and lands in the core slice `i`, then `μ` satisfies
`SliceComparison` with constant `card κ · B / κ₀`.
-/

open Set Filter Function MeasureTheory Complex Metric Bornology
open scoped Manifold Topology ENNReal

noncomputable section

namespace PLaplaceGenus

/-- The real coordinates `ℂ ≃ ℝ²` (`1, i`). -/
def cplxCoord : ℂ ≃ₗᵢ[ℝ] ChartPlane := Complex.orthonormalBasisOneI.repr

theorem measurePreserving_cplxCoord : MeasurePreserving cplxCoord volume volume :=
  cplxCoord.measurePreserving

theorem measurableEmbedding_cplxCoord : MeasurableEmbedding cplxCoord :=
  cplxCoord.toHomeomorph.measurableEmbedding

theorem pushDensityMeasure_le_smul {S : Set ChartPlane} (hS : MeasurableSet S) {r : ChartPlane → ℝ}
    {B : ℝ} (hB : ∀ q ∈ S, r q ≤ B) :
    (volume.restrict S).withDensity (fun q => ENNReal.ofReal (r q)) ≤
      ENNReal.ofReal B • volume.restrict S := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, ← setLIntegral_const]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  exact (ae_restrict_iff' hS).2 (Eventually.of_forall fun q hq => ENNReal.ofReal_le_ofReal (hB q hq))

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  {F : HolChartFamily Y ι} {X : Set Y}
  {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

omit [Fintype ι] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **One chart piece.** On a piece `A` where `τ = cplxCoord ∘ chart_i ∘ ψ ∘ φ` is injective with
`|det Dτ| ≥ κ₀` and lands in the core slice `i`, the integral of `G ∘ ψ ∘ φ` is dominated by the
slice integral. -/
theorem setLIntegral_comp_le_coreSlice {φ : ChartPlane → M} {ψ : M → Y} {i : ι}
    {A : Set ChartPlane} (hA : MeasurableSet A)
    (hsrc : ∀ q ∈ A, ψ (φ q) ∈ (F.chart i).source ∧ F.chart i (ψ (φ q)) ∈ F.coreSlice X i)
    {τ' : ChartPlane → ChartPlane →L[ℝ] ChartPlane}
    (hτ : ∀ q ∈ A, HasFDerivWithinAt (fun q => cplxCoord (F.chart i (ψ (φ q)))) (τ' q) A q)
    (hinj : InjOn (fun q => cplxCoord (F.chart i (ψ (φ q)))) A)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hdet : ∀ q ∈ A, κ₀ ≤ |(τ' q).det|) (G : Y → ℝ≥0∞) :
    ∫⁻ q in A, G (ψ (φ q)) ≤
      ENNReal.ofReal κ₀⁻¹ * ∫⁻ z in F.coreSlice X i, G ((F.chart i).symm z) := by
  set G' : ChartPlane → ℝ≥0∞ := fun w => G ((F.chart i).symm (cplxCoord.symm w))
  have e1 : ∫⁻ q in A, G (ψ (φ q)) = ∫⁻ q in A, G' (cplxCoord (F.chart i (ψ (φ q)))) :=
    setLIntegral_congr_fun hA fun q hq => by
      simp only [G', LinearIsometryEquiv.symm_apply_apply, (F.chart i).left_inv (hsrc q hq).1]
  rw [e1]
  refine (lintegral_comp_le_of_le_abs_det hA hτ hinj hκ₀ hdet G').trans ?_
  gcongr
  calc ∫⁻ w in (fun q => cplxCoord (F.chart i (ψ (φ q)))) '' A, G' w
      ≤ ∫⁻ w in cplxCoord '' F.coreSlice X i, G' w := by
        refine lintegral_mono_set ?_
        rintro _ ⟨q, hq, rfl⟩
        exact ⟨_, (hsrc q hq).2, rfl⟩
    _ = ∫⁻ z in F.coreSlice X i, G ((F.chart i).symm z) := by
        rw [← measurePreserving_cplxCoord.setLIntegral_comp_emb measurableEmbedding_cplxCoord]
        simp only [G', LinearIsometryEquiv.symm_apply_apply]

/-- **The slice comparison for a finite sum of pushed densities.** -/
theorem sliceComparison_sum_pushDensity {κ : Type*} [Fintype κ]
    (Dm : κ → Set ChartPlane) (hDm : ∀ k, MeasurableSet (Dm k))
    (φ : κ → ChartPlane → M) (hφ : ∀ k, ContinuousOn (φ k) (Dm k))
    (dens : κ → ChartPlane → ℝ) {B : ℝ} (hB : ∀ k, ∀ q ∈ Dm k, dens k q ≤ B)
    (ψ : M → Y) (A : κ → ι → Set ChartPlane) (hAm : ∀ k i, MeasurableSet (A k i))
    (hcov : ∀ k, Dm k ⊆ ⋃ i, A k i)
    (hsrc : ∀ k i, ∀ q ∈ A k i,
      ψ (φ k q) ∈ (F.chart i).source ∧ F.chart i (ψ (φ k q)) ∈ F.coreSlice X i)
    (τ' : κ → ι → ChartPlane → ChartPlane →L[ℝ] ChartPlane)
    (hτ : ∀ k i, ∀ q ∈ A k i,
      HasFDerivWithinAt (fun q => cplxCoord (F.chart i (ψ (φ k q)))) (τ' k i q) (A k i) q)
    (hinj : ∀ k i, InjOn (fun q => cplxCoord (F.chart i (ψ (φ k q)))) (A k i))
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hdet : ∀ k i, ∀ q ∈ A k i, κ₀ ≤ |(τ' k i q).det|) :
    F.SliceComparison X (∑ k, pushDensityMeasure volume (Dm k) (φ k) (dens k)) ψ
      ((Fintype.card κ : ℝ≥0∞) * (ENNReal.ofReal B * ENNReal.ofReal κ₀⁻¹)) := by
  intro G hG
  set S := ∑ i, ∫⁻ z in F.coreSlice X i, G ((F.chart i).symm z)
  have hk : ∀ k, ∫⁻ x, G (ψ x) ∂(pushDensityMeasure volume (Dm k) (φ k) (dens k)) ≤
      ENNReal.ofReal B * ENNReal.ofReal κ₀⁻¹ * S := by
    intro k
    unfold pushDensityMeasure
    rw [lintegral_map' hG.aemeasurable (aemeasurable_pushDensity (hDm k) (hφ k) _)]
    calc ∫⁻ q, G (ψ (φ k q)) ∂((volume.restrict (Dm k)).withDensity
          fun q => ENNReal.ofReal (dens k q))
        ≤ ∫⁻ q, G (ψ (φ k q)) ∂(ENNReal.ofReal B • volume.restrict (Dm k)) :=
          lintegral_mono' (pushDensityMeasure_le_smul (hDm k) (hB k)) le_rfl
      _ = ENNReal.ofReal B * ∫⁻ q in Dm k, G (ψ (φ k q)) := lintegral_smul_measure _ _
      _ ≤ ENNReal.ofReal B * ∑ i, ∫⁻ q in A k i, G (ψ (φ k q)) := by
          gcongr
          refine (lintegral_mono_set (hcov k)).trans ?_
          refine (lintegral_iUnion_le _ _).trans (le_of_eq ?_)
          exact tsum_fintype _
      _ ≤ ENNReal.ofReal B * ∑ i, ENNReal.ofReal κ₀⁻¹ *
            ∫⁻ z in F.coreSlice X i, G ((F.chart i).symm z) := by
          gcongr with i
          exact setLIntegral_comp_le_coreSlice (hAm k i) (hsrc k i) (hτ k i) (hinj k i) hκ₀
            (hdet k i) G
      _ = ENNReal.ofReal B * ENNReal.ofReal κ₀⁻¹ * S := by
          rw [← Finset.mul_sum, mul_assoc]
  rw [lintegral_finsetSum_measure]
  calc ∑ k, ∫⁻ x, G (ψ x) ∂(pushDensityMeasure volume (Dm k) (φ k) (dens k))
      ≤ ∑ _k : κ, ENNReal.ofReal B * ENNReal.ofReal κ₀⁻¹ * S := Finset.sum_le_sum fun k _ => hk k
    _ = (Fintype.card κ : ℝ≥0∞) * (ENNReal.ofReal B * ENNReal.ofReal κ₀⁻¹) * S := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- A uniform positive lower bound for `|det τ'|` on a compact set where `τ'` is continuous with
nonzero determinant. -/
theorem exists_pos_le_abs_det {K : Set ChartPlane} (hK : IsCompact K)
    {τ' : ChartPlane → ChartPlane →L[ℝ] ChartPlane} (hc : ContinuousOn τ' K)
    (hdet : ∀ q ∈ K, (τ' q).det ≠ 0) : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ q ∈ K, κ₀ ≤ |(τ' q).det| := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun q hq => hq.elim⟩
  have hcd : ContinuousOn (fun q => |(τ' q).det|) K :=
    continuous_abs.comp_continuousOn (ContinuousLinearMap.continuous_det.comp_continuousOn hc)
  obtain ⟨q₀, hq₀, hmin⟩ := hK.exists_isMinOn hne hcd
  exact ⟨|(τ' q₀).det|, abs_pos.2 (hdet q₀ hq₀), fun q hq => hmin hq⟩

/-- **The slice comparison, compact form.** As `sliceComparison_sum_pushDensity`, with the
uniform Jacobian bound replaced by: `τ'` is continuous with nonzero determinant on a compact set
`K k i ⊇ A k i`. -/
theorem exists_sliceComparison_sum_pushDensity {κ : Type*} [Fintype κ]
    (Dm : κ → Set ChartPlane) (hDm : ∀ k, MeasurableSet (Dm k))
    (φ : κ → ChartPlane → M) (hφ : ∀ k, ContinuousOn (φ k) (Dm k))
    (dens : κ → ChartPlane → ℝ) {B : ℝ} (hB : ∀ k, ∀ q ∈ Dm k, dens k q ≤ B)
    (ψ : M → Y) (A : κ → ι → Set ChartPlane) (hAm : ∀ k i, MeasurableSet (A k i))
    (hcov : ∀ k, Dm k ⊆ ⋃ i, A k i)
    (hsrc : ∀ k i, ∀ q ∈ A k i,
      ψ (φ k q) ∈ (F.chart i).source ∧ F.chart i (ψ (φ k q)) ∈ F.coreSlice X i)
    (K : κ → ι → Set ChartPlane) (hK : ∀ k i, IsCompact (K k i)) (hAK : ∀ k i, A k i ⊆ K k i)
    (τ' : κ → ι → ChartPlane → ChartPlane →L[ℝ] ChartPlane)
    (hτ : ∀ k i, ∀ q ∈ A k i,
      HasFDerivWithinAt (fun q => cplxCoord (F.chart i (ψ (φ k q)))) (τ' k i q) (A k i) q)
    (hτc : ∀ k i, ContinuousOn (τ' k i) (K k i))
    (hdet : ∀ k i, ∀ q ∈ K k i, (τ' k i q).det ≠ 0)
    (hinj : ∀ k i, InjOn (fun q => cplxCoord (F.chart i (ψ (φ k q)))) (A k i)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      F.SliceComparison X (∑ k, pushDensityMeasure volume (Dm k) (φ k) (dens k)) ψ C := by
  have h := fun k i => exists_pos_le_abs_det (hK k i) (hτc k i) (hdet k i)
  choose κ hκ hκle using h
  set κ₀ : ℝ := (1 + ∑ k, ∑ i, (κ k i)⁻¹)⁻¹
  have hsum : 0 ≤ ∑ k, ∑ i, (κ k i)⁻¹ :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => (inv_pos.2 (hκ k i)).le
  have hκ₀ : 0 < κ₀ := inv_pos.2 (by linarith)
  have hle : ∀ k i, κ₀ ≤ κ k i := by
    intro k i
    have h1 : (κ k i)⁻¹ ≤ ∑ k, ∑ i, (κ k i)⁻¹ :=
      (Finset.single_le_sum (f := fun i => (κ k i)⁻¹)
        (fun i _ => (inv_pos.2 (hκ k i)).le) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun k => ∑ i, (κ k i)⁻¹)
        (fun k _ => Finset.sum_nonneg fun i _ => (inv_pos.2 (hκ k i)).le) (Finset.mem_univ k))
    calc κ₀ ≤ ((κ k i)⁻¹)⁻¹ :=
          inv_anti₀ (inv_pos.2 (hκ k i)) (by linarith)
      _ = κ k i := inv_inv _
  refine ⟨_, ?_, sliceComparison_sum_pushDensity Dm hDm φ hφ dens hB ψ A hAm hcov hsrc τ' hτ hinj
    hκ₀ fun k i q hq => (hle k i).trans (hκle k i q (hAK k i hq))⟩
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.setLIntegral_comp_le_coreSlice
#print axioms PLaplaceGenus.HolChartFamily.sliceComparison_sum_pushDensity
#print axioms PLaplaceGenus.HolChartFamily.exists_sliceComparison_sum_pushDensity
