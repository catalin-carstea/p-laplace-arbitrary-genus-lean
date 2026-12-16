import SecondLemma7TransferInterior

/-!
# Lemma 7 for surface 2: the unweighted reading `Φ₀ = |s u_z| G^{-1/2}` is intrinsic

For `s, u` smooth over an open `N ⊇ X`, a metric weight `G` (`WeightLaw`) positive and continuous
on open sets `O i ⊇ coreSlice X i`, and a chart family whose core interiors cover `X`, the
reading `‖s u_z‖ · exp(-½ log G)` does not depend on the chart (`conductivityFieldRaw_law` and
the law of `G`). Hence it defines a function `weightedFieldNorm` on `Y`, nonnegative, continuous
on `X` and with the prescribed reading on every core slice of `X`.

This removes `Φ₀` from the solution transfer:

* `weightedFieldNorm`, `weightedFieldNorm_reading`, `continuousOn_weightedFieldNorm`.
* `SecondLemma7SolutionTransferField` (residual) : the solution transfer with `Φ₀` the fixed
  function `weightedFieldNorm R.F s u G` and the equation only over `interior MY`.
* `secondLemma7SolutionTransferInterior_of_field`,
  `secondLemma7ImmersionTransfer_of_field`, `secondLemma7ChartPremise_of_field`.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {κ : Type*}

/-- The chart reading `‖s u_z‖ G^{-1/2}`. -/
def fieldWeightReading (F : HolChartFamily Y κ) (s u : Y → ℝ) (G : κ → ℂ → ℝ) (i : κ)
    (z : ℂ) : ℝ :=
  ‖F.conductivityFieldRaw s u i z‖ * Real.exp (-(1 / 2) * Real.log (G i z))

open Classical in
/-- The intrinsic function `|s du|_g` on `Y`, read in a chart whose core interior contains the
point (zero off the cores). -/
def weightedFieldNorm (F : HolChartFamily Y κ) (s u : Y → ℝ) (G : κ → ℂ → ℝ) (p : Y) : ℝ :=
  if h : ∃ i, p ∈ F.coreSet i then F.fieldWeightReading s u G h.choose (F.chart h.choose p)
  else 0

theorem weightedFieldNorm_nonneg (F : HolChartFamily Y κ) (s u : Y → ℝ) (G : κ → ℂ → ℝ)
    (p : Y) : 0 ≤ F.weightedFieldNorm s u G p := by
  unfold weightedFieldNorm fieldWeightReading
  split_ifs
  · positivity
  · exact le_rfl

/-- The algebra of the chart change: `‖A t‖ exp(-½ log (g ‖t‖²)) = ‖A‖ exp(-½ log g)`. -/
theorem norm_mul_exp_log_law (A t : ℂ) {g : ℝ} (hg : 0 < g) (ht : 0 < g * ‖t‖ ^ 2) :
    ‖A * t‖ * Real.exp (-(1 / 2) * Real.log (g * ‖t‖ ^ 2)) =
      ‖A‖ * Real.exp (-(1 / 2) * Real.log g) := by
  have ht0 : 0 < ‖t‖ := by
    rcases (norm_nonneg t).lt_or_eq with h | h
    · exact h
    · rw [← h] at ht; simp at ht
  rw [Real.log_mul hg.ne' (by positivity), Real.log_pow, norm_mul]
  have e : -(1 / 2) * (Real.log g + ((2 : ℕ) : ℝ) * Real.log ‖t‖) =
      -(1 / 2) * Real.log g + -Real.log ‖t‖ := by push_cast; ring
  rw [e, Real.exp_add, Real.exp_neg, Real.exp_log ht0]
  field_simp

variable [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {F : HolChartFamily Y κ}

/-- **Chart independence of the reading.** -/
theorem fieldWeightReading_transition {N X : Set Y} (hN : IsOpen N) (hXN : X ⊆ N)
    {s u : Y → ℝ} (hu : ChartSmoothOn F N u) {G : κ → ℂ → ℝ} (hG : WeightLaw F G)
    {O : κ → Set ℂ} (hXO : ∀ i, F.coreSlice X i ⊆ O i) (hG0 : ∀ i, ∀ z ∈ O i, 0 < G i z)
    {i j : κ} {z w : ℂ} (hz : z ∈ F.coreSlice X i) (hw : w ∈ F.core j)
    (hzw : (F.chart j).symm w = (F.chart i).symm z) :
    F.fieldWeightReading s u G j w = F.fieldWeightReading s u G i z := by
  have hzt : z ∈ (F.chart i).target := F.core_subset_target i hz.1
  have hwt : w ∈ (F.chart j).target := F.core_subset_target j hw
  have hov : z ∈ F.overlap i j := ⟨hzt, by
    show (F.chart i).symm z ∈ (F.chart j).source
    rw [← hzw]; exact (F.chart j).map_target hwt⟩
  have htr : F.transition i j z = w := by
    simp only [transition, ← hzw, (F.chart j).right_inv hwt]
  have hzN : z ∈ F.openSlice N i := ⟨hzt, hXN hz.2⟩
  have hA := conductivityFieldRaw_law (s := s) hN hu hov hzN
  have hGl := hG i j z hov
  rw [htr] at hA hGl
  have hwX : w ∈ F.coreSlice X j := ⟨hw, by simp only [mem_preimage, hzw]; exact hz.2⟩
  have hGj : 0 < G j w := hG0 j w (hXO j hwX)
  have hGi : 0 < G i z := hG0 i z (hXO i hz)
  unfold fieldWeightReading
  rw [hA, hGl]
  rw [hGl] at hGi
  exact (norm_mul_exp_log_law _ _ hGj hGi).symm

/-- **The reading of `weightedFieldNorm` on the core slices.** -/
theorem weightedFieldNorm_reading {N X : Set Y} (hN : IsOpen N) (hXN : X ⊆ N)
    (hcov : F.covers X) {s u : Y → ℝ} (hu : ChartSmoothOn F N u) {G : κ → ℂ → ℝ}
    (hG : WeightLaw F G) {O : κ → Set ℂ} (hXO : ∀ i, F.coreSlice X i ⊆ O i)
    (hG0 : ∀ i, ∀ z ∈ O i, 0 < G i z) {i : κ} {z : ℂ} (hz : z ∈ F.coreSlice X i) :
    F.weightedFieldNorm s u G ((F.chart i).symm z) = F.fieldWeightReading s u G i z := by
  have hp : ∃ j, (F.chart i).symm z ∈ F.coreSet j := mem_iUnion.1 (hcov hz.2)
  unfold weightedFieldNorm
  split_ifs
  obtain ⟨w, hw, hwp⟩ := hp.choose_spec
  generalize hp.choose = j at hw hwp ⊢
  have hwt : w ∈ (F.chart j).target := F.core_subset_target _ (interior_subset hw)
  have e : F.chart j ((F.chart i).symm z) = w := by
    rw [← hwp, (F.chart j).right_inv hwt]
  rw [e]
  exact fieldWeightReading_transition hN hXN hu hG hXO hG0 hz (interior_subset hw) hwp

/-- **Continuity of `weightedFieldNorm` on `X`.** -/
theorem continuousOn_weightedFieldNorm {N X : Set Y} (hN : IsOpen N) (hXN : X ⊆ N)
    (hcov : F.covers X) {s u : Y → ℝ}
    (hs : ∀ i, ContDiffOn ℝ ∞ (F.chartRead s i) (F.openSlice N i)) (hu : ChartSmoothOn F N u)
    {G : κ → ℂ → ℝ} (hG : WeightLaw F G) {O : κ → Set ℂ} (hO : ∀ i, IsOpen (O i))
    (hXO : ∀ i, F.coreSlice X i ⊆ O i) (hGc : ∀ i, ContinuousOn (G i) (O i))
    (hG0 : ∀ i, ∀ z ∈ O i, 0 < G i z) : ContinuousOn (F.weightedFieldNorm s u G) X := by
  intro p hpX
  obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 (hcov hpX)
  set e := F.chart j
  have hwt : w ∈ e.target := F.core_subset_target j (interior_subset hw)
  have hwX : w ∈ F.coreSlice X j := ⟨interior_subset hw, hpX⟩
  have hwN : w ∈ F.openSlice N j := ⟨hwt, hXN hpX⟩
  -- the reading in chart `j` is continuous at `w`
  have hA : ContinuousAt (F.conductivityFieldRaw s u j) w :=
    ((contDiffOn_conductivityFieldRaw hN hu hs j).continuousOn).continuousAt
      ((isOpen_openSlice hN j).mem_nhds hwN)
  have hGw : ContinuousAt (G j) w := (hGc j).continuousAt ((hO j).mem_nhds (hXO j hwX))
  have hR : ContinuousAt (F.fieldWeightReading s u G j) w := by
    unfold fieldWeightReading
    exact hA.norm.mul (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
      (hGw.log (hG0 j w (hXO j hwX)).ne')))
  have hp : e.symm w ∈ e.source := e.map_target hwt
  have hRe : ContinuousAt (fun q => F.fieldWeightReading s u G j (e q)) (e.symm w) := by
    have hR' : ContinuousAt (F.fieldWeightReading s u G j) (e (e.symm w)) := by
      rw [e.right_inv hwt]; exact hR
    exact hR'.comp (e.continuousAt hp)
  refine (hRe.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
  · have hV : F.coreSet j ∈ 𝓝 (e.symm w) := (F.isOpen_coreSet j).mem_nhds ⟨w, hw, rfl⟩
    filter_upwards [nhdsWithin_le_nhds hV, self_mem_nhdsWithin] with q hq hqX
    obtain ⟨w', hw', rfl⟩ := hq
    have hw't : w' ∈ e.target := F.core_subset_target j (interior_subset hw')
    have hw'X : w' ∈ F.coreSlice X j := ⟨interior_subset hw', hqX⟩
    rw [weightedFieldNorm_reading hN hXN hcov hu hG hXO hG0 hw'X, e.right_inv hw't]
  · rw [weightedFieldNorm_reading hN hXN hcov hu hG hXO hG0 hwX, e.right_inv hwt]

end HolChartFamily

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

open HolChartFamily in
/-- **Residual hypothesis (solution transfer with the intrinsic reading).** As
`SecondLemma7SolutionTransferInterior`, with `Φ₀` the fixed intrinsic function
`weightedFieldNorm R.F s u G = |s du|_g`: for every smoothly immersed realization `R`, an open
`N ⊇ MY` and a smooth `s > 0` over `N`, and for every metric weight `G` constants `a, b ≥ 0` such
that every smooth real `C₂`-solution `v` has a real `u`, smooth over `N`, solving
`div (s² ∇u) = 0` over `interior MY`, with `‖dv‖ ≤ a |s du|_g ∘ R.emb` on the closed chart cores
and `|s du|_g ∘ R.emb ≤ b ‖dv‖` at the inner face points. -/
def SecondLemma7SolutionTransferField (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₂ : SurfaceConductivityDensity c) (h₂ : C₂.IsSmooth c),
      ∀ R : EnlargedConformalRealization hA
          (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient), R.IsSmoothImmersion →
        ∃ N : Set R.Y, IsOpen N ∧ range R.emb ⊆ N ∧
        ∃ s : R.Y → ℝ, (∀ i, ContDiffOn ℝ ∞ (R.F.chartRead s i) (R.F.openSlice N i)) ∧
          (∀ p ∈ N, 0 < s p) ∧
        ∀ (G : R.κ → ℂ → ℝ) (O : R.κ → Set ℂ), WeightLaw R.F G → (∀ i, IsOpen (O i)) →
          (∀ i, R.F.coreSlice (range R.emb) i ⊆ O i) → (∀ i, ContDiffOn ℝ ∞ (G i) (O i)) →
          (∀ i, ∀ z ∈ O i, 0 < G i z) →
        ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
        ∀ v : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v →
        (∀ k', ∀ q ∈ (c k').domain,
          chartDivergence (fun x => C₂.coeff k' x *ᵥ surfaceChartCovector v (c k') x) q = 0) →
        ∃ u : R.Y → ℝ, ChartSmoothOn R.F N u ∧
          (∀ i, ∀ z ∈ R.F.openSlice (interior (range R.emb)) i,
            R.F.sqConductivityExpr s u i z = 0) ∧
          (∀ k, ∀ q ∈ (c k).coordinateClosure,
            ‖surfaceChartCovector v (c k) q‖ ≤
              a * R.F.weightedFieldNorm s u G (R.emb ((c k).coordinates.symm q))) ∧
          ∀ k y, InnerFacePoint c k y →
            R.F.weightedFieldNorm s u G
                (R.emb ((c k).coordinates.symm (chartProductCoordinates.symm (0, y)))) ≤
              b * ‖surfaceChartCovector v (c k) (chartProductCoordinates.symm (0, y))‖

/-- **The interior solution transfer from the transfer with the intrinsic reading.** -/
theorem secondLemma7SolutionTransferInterior_of_field
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hS : SecondLemma7SolutionTransferField c) : SecondLemma7SolutionTransferInterior c := by
  intro hA hcover hbd C₂ h₂ R hE
  obtain ⟨N, hN, hMN, s, hs, hs0, hrest⟩ := hS hA hcover hbd C₂ h₂ R hE
  refine ⟨N, hN, hMN, s, hs, hs0, fun G O hG hO hMO hGs hG0 => ?_⟩
  obtain ⟨a, b, ha, hb, hsol⟩ := hrest G O hG hO hMO hGs hG0
  refine ⟨a, b, ha, hb, fun v hv hdiv => ?_⟩
  obtain ⟨u, hu, heq, hle, hge⟩ := hsol v hv hdiv
  have hcov : R.F.covers (range R.emb) := fun p hp =>
    R.setting.hF (interior_subset (R.setting.hΩK (R.setting.hMΩ hp)))
  refine ⟨u, R.F.weightedFieldNorm s u G, hu, heq,
    HolChartFamily.continuousOn_weightedFieldNorm hN hMN hcov hs hu hG hO hMO
      (fun i => (hGs i).continuousOn) hG0,
    R.F.weightedFieldNorm_nonneg s u G, fun i z hz => ?_, hle, hge⟩
  exact HolChartFamily.weightedFieldNorm_reading hN hMN hcov hu hG hMO hG0
    (HolChartFamily.coreOpenSlice_subset_coreSlice interior_subset i hz)

/-- **`SecondLemma7ImmersionTransfer`** from the harmonic reading transfer and the solution
transfer with the intrinsic reading. -/
theorem secondLemma7ImmersionTransfer_of_field
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hH : SecondLemma7HarmonicReadingTransfer c) (hS : SecondLemma7SolutionTransferField c) :
    SecondLemma7ImmersionTransfer c :=
  secondLemma7ImmersionTransfer_of_interior hH (secondLemma7SolutionTransferInterior_of_field hS)

/-- **`SecondLemma7ChartPremise`** from the harmonic reading transfer and the solution transfer
with the intrinsic reading. -/
theorem secondLemma7ChartPremise_of_field
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hH : SecondLemma7HarmonicReadingTransfer c) (hS : SecondLemma7SolutionTransferField c) :
    SecondLemma7ChartPremise c :=
  secondLemma7ChartPremise_of_interior hH (secondLemma7SolutionTransferInterior_of_field hS)

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.weightedFieldNorm_reading
#print axioms PLaplaceGenus.HolChartFamily.continuousOn_weightedFieldNorm
#print axioms PLaplaceGenus.secondLemma7SolutionTransferInterior_of_field
#print axioms PLaplaceGenus.secondLemma7ImmersionTransfer_of_field
#print axioms PLaplaceGenus.secondLemma7ChartPremise_of_field
