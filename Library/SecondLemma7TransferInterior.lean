import SecondLemma7TransferSplit

/-!
# Lemma 7 for surface 2: the solution transfer needs the equation only over `interior MY`

The equation `div (s² ∇u) = 0` of `SecondLemma7SolutionTransfer` is asked on the core slices of
`MY = range R.emb`, including points over the frontier of `MY`. For `s, u` smooth over an open
`N ⊇ MY` it suffices to have it over `interior MY` (in the whole chart targets): `MY` is the
closure of its interior (`subset_closure_interior`) and the equation is continuous.

* `chartSqConductivityEq_of_openSlice_interior` : the closure argument.
* `SecondLemma7SolutionTransferInterior` (residual) : `SecondLemma7SolutionTransfer` with the
  equation only on the open slices of `interior MY`.
* `secondLemma7SolutionTransfer_of_interior`.
* `secondLemma7ImmersionTransfer_of_interior`, `secondLemma7ChartPremise_of_interior` : the
  composites from `SecondLemma7HarmonicReadingTransfer` and the interior solution transfer.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology Laplacian

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {κ : Type*}

/-- The chart expression of the equation `s Δu + 2 ∇s · ∇u` at `z`. -/
def sqConductivityExpr (F : HolChartFamily Y κ) (s u : Y → ℝ) (i : κ) (z : ℂ) : ℂ :=
  (F.chartRead s i z : ℂ) * Δ (fun w => (F.chartRead u i w : ℂ)) z +
    2 * ((fderiv ℝ (F.chartRead s i) z 1 : ℂ) *
        fderiv ℝ (fun w => (F.chartRead u i w : ℂ)) z 1 +
      (fderiv ℝ (F.chartRead s i) z Complex.I : ℂ) *
        fderiv ℝ (fun w => (F.chartRead u i w : ℂ)) z Complex.I)

theorem continuousAt_sqConductivityExpr {F : HolChartFamily Y κ} {s u : Y → ℝ} {i : κ}
    {W : Set ℂ} (hW : IsOpen W) (hs : ContDiffOn ℝ ∞ (F.chartRead s i) W)
    (hu : ContDiffOn ℝ ∞ (fun w => (F.chartRead u i w : ℂ)) W) {z : ℂ} (hz : z ∈ W) :
    ContinuousAt (F.sqConductivityExpr s u i) z := by
  have hWz : W ∈ 𝓝 z := hW.mem_nhds hz
  have hsz : ContDiffAt ℝ ∞ (F.chartRead s i) z := hs.contDiffAt hWz
  have huz : ContDiffAt ℝ ∞ (fun w => (F.chartRead u i w : ℂ)) z := hu.contDiffAt hWz
  have hs0 : ContinuousAt (F.chartRead s i) z := hsz.continuousAt
  have hs1 : ContinuousAt (fderiv ℝ (F.chartRead s i)) z :=
    (hs.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt hWz
  have hu1 : ContinuousAt (fderiv ℝ (fun w => (F.chartRead u i w : ℂ))) z :=
    (hu.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt hWz
  have hu2 : ContinuousAt (iteratedFDeriv ℝ 2 (fun w => (F.chartRead u i w : ℂ))) z :=
    huz.continuousAt_iteratedFDeriv (by simp)
  have hΔ : ContinuousAt (Δ (fun w => (F.chartRead u i w : ℂ))) z := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    have e1 : ContinuousAt (fun x => iteratedFDeriv ℝ 2 (fun w => (F.chartRead u i w : ℂ)) x
        ![1, 1]) z :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℂ ![1, 1]).continuous.continuousAt.comp
        hu2
    have e2 : ContinuousAt (fun x => iteratedFDeriv ℝ 2 (fun w => (F.chartRead u i w : ℂ)) x
        ![Complex.I, Complex.I]) z :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℂ
        ![Complex.I, Complex.I]).continuous.continuousAt.comp hu2
    exact e1.add e2
  have ev : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (v : ℂ)
      {f : ℂ → ℂ →L[ℝ] G}, ContinuousAt f z → ContinuousAt (fun x => f x v) z :=
    fun v _ hf => (ContinuousLinearMap.apply ℝ _ v).continuous.continuousAt.comp hf
  unfold sqConductivityExpr
  refine ((Complex.continuous_ofReal.continuousAt.comp hs0).mul hΔ).add
    (continuousAt_const.mul ?_)
  refine ((Complex.continuous_ofReal.continuousAt.comp (ev 1 hs1)).mul (ev 1 hu1)).add
    ((Complex.continuous_ofReal.continuousAt.comp (ev Complex.I hs1)).mul (ev Complex.I hu1))

/-- A chart point over `closure (interior X)` lies in the closure of the open slice of
`interior X`. -/
theorem mem_closure_openSlice_interior (F : HolChartFamily Y κ) {X : Set Y}
    (hX : X ⊆ closure (interior X)) {i : κ} {z : ℂ} (hz : z ∈ (F.chart i).target)
    (hzX : (F.chart i).symm z ∈ X) : z ∈ closure (F.openSlice (interior X) i) := by
  set e := F.chart i
  set p := e.symm z
  have hp : p ∈ e.source := e.map_target hz
  have hep : e p = z := e.right_inv hz
  rw [mem_closure_iff_nhds]
  intro V hV
  have hc : ContinuousAt e p := e.continuousAt hp
  have hV' : e ⁻¹' V ∩ e.source ∈ 𝓝 p :=
    inter_mem (hc.preimage_mem_nhds (by rw [hep]; exact hV)) (e.open_source.mem_nhds hp)
  obtain ⟨q, ⟨hqV, hqs⟩, hqX⟩ := mem_closure_iff_nhds.1 (hX hzX) _ hV'
  refine ⟨e q, hqV, e.map_source hqs, ?_⟩
  show e.symm (e q) ∈ interior X
  rw [e.left_inv hqs]
  exact hqX

/-- **The equation over `MY` from the equation over `interior MY`.** -/
theorem chartSqConductivityEq_of_openSlice_interior {F : HolChartFamily Y κ} {N X : Set Y}
    (hN : IsOpen N) (hXN : X ⊆ N) (hX : X ⊆ closure (interior X)) {s u : Y → ℝ}
    (hs : ∀ i, ContDiffOn ℝ ∞ (F.chartRead s i) (F.openSlice N i)) (hu : ChartSmoothOn F N u)
    (heq : ∀ i, ∀ z ∈ F.openSlice (interior X) i, F.sqConductivityExpr s u i z = 0) :
    ChartSqConductivityEq F X s u := by
  intro i z hz
  have hzt : z ∈ (F.chart i).target := F.core_subset_target i hz.1
  have hzN : z ∈ F.openSlice N i := ⟨hzt, hXN hz.2⟩
  have hcont := continuousAt_sqConductivityExpr (isOpen_openSlice hN i) (hs i) (hu i) hzN
  have hcl := mem_closure_image hcont (F.mem_closure_openSlice_interior hX hzt hz.2)
  have hsub : F.sqConductivityExpr s u i '' F.openSlice (interior X) i ⊆ {0} := by
    rintro _ ⟨w, hw, rfl⟩
    exact heq i w hw
  have h0 := closure_mono hsub hcl
  rw [closure_singleton] at h0
  exact h0

end HolChartFamily

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

open HolChartFamily in
/-- **Residual hypothesis (solution transfer, equation over `interior MY`).** As
`SecondLemma7SolutionTransfer`, with the equation `div (s² ∇u) = 0` asked only at the chart
points over `interior MY` (`openSlice (interior MY)`), where it is the Liouville relation for the
`C₂`-conformal charts. -/
def SecondLemma7SolutionTransferInterior (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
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
        ∃ u Φ₀ : R.Y → ℝ, ChartSmoothOn R.F N u ∧
          (∀ i, ∀ z ∈ R.F.openSlice (interior (range R.emb)) i,
            R.F.sqConductivityExpr s u i z = 0) ∧
          ContinuousOn Φ₀ (range R.emb) ∧ (∀ p, 0 ≤ Φ₀ p) ∧
          (∀ i, ∀ z ∈ R.F.coreOpenSlice (interior (range R.emb)) i,
            Φ₀ ((R.F.chart i).symm z) = ‖R.F.conductivityFieldRaw s u i z‖ *
              Real.exp (-(1 / 2) * Real.log (G i z))) ∧
          (∀ k, ∀ q ∈ (c k).coordinateClosure,
            ‖surfaceChartCovector v (c k) q‖ ≤ a * Φ₀ (R.emb ((c k).coordinates.symm q))) ∧
          ∀ k y, InnerFacePoint c k y →
            Φ₀ (R.emb ((c k).coordinates.symm (chartProductCoordinates.symm (0, y)))) ≤
              b * ‖surfaceChartCovector v (c k) (chartProductCoordinates.symm (0, y))‖

/-- **`SecondLemma7SolutionTransfer` from the equation over `interior MY`.** -/
theorem secondLemma7SolutionTransfer_of_interior
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hS : SecondLemma7SolutionTransferInterior c) : SecondLemma7SolutionTransfer c := by
  intro hA hcover hbd C₂ h₂ R hE
  obtain ⟨N, hN, hMN, s, hs, hs0, hrest⟩ := hS hA hcover hbd C₂ h₂ R hE
  refine ⟨N, hN, hMN, s, hs, hs0, fun G O hG hO hMO hGs hG0 => ?_⟩
  obtain ⟨a, b, ha, hb, hsol⟩ := hrest G O hG hO hMO hGs hG0
  refine ⟨a, b, ha, hb, fun v hv hdiv => ?_⟩
  obtain ⟨u, Φ₀, hu, heq, hrest'⟩ := hsol v hv hdiv
  exact ⟨u, Φ₀, hu, HolChartFamily.chartSqConductivityEq_of_openSlice_interior hN hMN
    R.subset_closure_interior hs hu heq, hrest'⟩

/-- **`SecondLemma7ImmersionTransfer`** from the harmonic reading transfer and the interior
solution transfer. -/
theorem secondLemma7ImmersionTransfer_of_interior
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hH : SecondLemma7HarmonicReadingTransfer c) (hS : SecondLemma7SolutionTransferInterior c) :
    SecondLemma7ImmersionTransfer c :=
  secondLemma7ImmersionTransfer_of_split hH (secondLemma7SolutionTransfer_of_interior hS)

/-- **`SecondLemma7ChartPremise`** from the harmonic reading transfer and the interior solution
transfer. -/
theorem secondLemma7ChartPremise_of_interior
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hH : SecondLemma7HarmonicReadingTransfer c) (hS : SecondLemma7SolutionTransferInterior c) :
    SecondLemma7ChartPremise c :=
  secondLemma7ChartPremise_of_split hH (secondLemma7SolutionTransfer_of_interior hS)

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.chartSqConductivityEq_of_openSlice_interior
#print axioms PLaplaceGenus.secondLemma7SolutionTransfer_of_interior
#print axioms PLaplaceGenus.secondLemma7ImmersionTransfer_of_interior
#print axioms PLaplaceGenus.secondLemma7ChartPremise_of_interior
