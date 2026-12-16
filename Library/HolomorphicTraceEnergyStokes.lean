import SurfaceStokesGreen
import SurfaceDensityBoundaryRegularity
import DensityChange

/-!
# Stokes for `d(h dl)` on the bordered surface

The surface integral of a scalar `2`-form density is defined with a partition
of unity, `∑ᵢ ∫ ρᵢ fᵢ` over the open chart half-balls. For a density family
(transforming by the inverse Jacobian determinant on overlaps), the integral of
a density supported in chart `k` is the plain chart integral in chart `k`.

For smooth `h, l` the coefficient of `dh ∧ dl` in chart coordinates is
`covectorWedge ∇h ∇l = ∂₀h ∂₁l - ∂₁h ∂₀l`. Stokes gives
`∫_M dh ∧ dl = -∑ₖ ∫ ρₖ h ∂₁l` over the flat chart faces, where the first
coordinate of `chartProductCoordinates` is the inward normal (so the positive
boundary tangent is `-e₁`).
-/

open Set MeasureTheory TopologicalSpace Matrix TauCeti Filter Metric
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

/-- The coefficient of `ξ ∧ η` with respect to `dq₀ ∧ dq₁`. -/
def covectorWedge (ξ η : Covector) : ℝ := ξ 0 * η 1 - ξ 1 * η 0

theorem covectorWedge_mulVec (A : Mat₂) (ξ η : Covector) :
    covectorWedge (A *ᵥ ξ) (A *ᵥ η) = A.det * covectorWedge ξ η := by
  simp only [covectorWedge, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

theorem covectorWedge_comm (ξ η : Covector) : covectorWedge η ξ = -covectorWedge ξ η := by
  simp only [covectorWedge]; ring

theorem covectorWedge_sum_left {κ : Type*} (s : Finset κ) (ξ : κ → Covector) (η : Covector) :
    covectorWedge (∑ k ∈ s, ξ k) η = ∑ k ∈ s, covectorWedge (ξ k) η := by
  simp only [covectorWedge, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]

theorem continuous_covectorWedge : Continuous (fun p : Covector × Covector => covectorWedge p.1 p.2) := by
  unfold covectorWedge
  fun_prop

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

omit [Fintype ι] in
include hc horient in
theorem overlap_fderiv_det_pos {i j : ι} {q : ChartPlane} (hq : q ∈ (c i).overlapInterior (c j)) :
    0 < (fderiv ℝ ((c i).coordinateChange (c j)) q).det := by
  obtain ⟨_, B, δ, hδ, hTbd⟩ :=
    RelativelyCompactSurfaceChart.coordinateChange_bounds (c i) (c j) (hc i) (hc j) (horient i j)
  exact hδ.trans_le (hTbd _ hq).2

/-- The partition-of-unity integral of a chart family of scalar densities. -/
def surfaceFormIntegral (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (f : ι → ChartPlane → ℝ) : ℝ :=
  ∑ i, ∫ q in ((c i).domain : Set ChartPlane), ρ i ((c i).coordinates.symm q) * f i q

include hc horient in
/-- **Single-chart integral of a scalar density.** If `f` transforms by the
inverse Jacobian determinant on chart overlaps, and `fᵢ` vanishes on the
part of chart `i` not overlapping chart `k`, then the partition integral
of `f` is its plain integral in chart `k`. -/
theorem surfaceFormIntegral_eq_single_chart
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (f : ι → ChartPlane → ℝ) (hf : ∀ i, ContinuousOn (f i) (c i).coordinateClosure)
    (hlaw : ∀ i j, ∀ x ∈ (c i).overlapInterior (c j),
      f j ((c i).coordinateChange (c j) x) =
        (fderiv ℝ ((c i).coordinateChange (c j)) x).det⁻¹ * f i x)
    (k : ι) (hsupp : ∀ i, ∀ q ∈ (c i).domain, q ∉ (c i).overlapInterior (c k) → f i q = 0) :
    surfaceFormIntegral (c := c) ρ f = ∫ q in ((c k).domain : Set ChartPlane), f k q := by
  let s (i : ι) (x : ChartPlane) := ρ i ((c i).coordinates.symm x)
  let t (i : ι) (y : ChartPlane) := ρ i ((c k).coordinates.symm y)
  have hOm (i j : ι) : MeasurableSet ((c i).overlapInterior (c j)) :=
    ((c i).isOpen_overlapInterior (c j) (hc i)).measurableSet
  -- step 1: restrict to the overlap with chart `k`
  have hrestrict (i : ι) :
      (∫ q in ((c i).domain : Set ChartPlane), s i q * f i q) =
        ∫ q in (c i).overlapInterior (c k), s i q * f i q :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (c i).domain.isOpen.measurableSet
      ((c i).overlapInterior_subset_domain (c k) (hc i))
      (fun q hq => by rw [hsupp i q hq.1 hq.2, mul_zero])
  -- step 2: change of variables into chart `k`
  have htransport (i : ι) :
      (∫ q in (c i).overlapInterior (c k), s i q * f i q) =
        ∫ y in (c k).overlapInterior (c i), t i y * f k y := by
    obtain ⟨hdiff, -⟩ := (c i).coordinateChange_bounds (c k) (hc i) (hc k) (horient i k)
    have hopen := (c i).isOpen_overlapInterior (c k) (hc i)
    rw [← (c i).coordinateChange_image_overlapInterior (c k)]
    refine (integral_image_eq_of_coordinate_density volume (hOm i k)
      (D := fun x => fderiv ℝ ((c i).coordinateChange (c k)) x) ?_
      (((c i).coordinateChange (c k)).injOn.mono ((c i).overlapInterior_subset_changeSource (c k)))
      ?_ _ _ ?_).symm
    · intro x hx
      exact ((hdiff.differentiableAt (hopen.mem_nhds hx)).hasFDerivAt).hasFDerivWithinAt
    · intro x hx
      exact overlap_fderiv_det_pos hc horient hx
    · filter_upwards [ae_restrict_mem (hOm i k)] with x hx
      simp only [t, s]
      rw [symm_coordinateChange_eq hx, hlaw i k x hx]
      ring
  -- step 3: sum the partition in chart `k`
  have hpart : ∀ᵐ y ∂(volume : Measure ChartPlane).restrict ((c k).domain : Set ChartPlane),
      (∑ i, ((c k).overlapInterior (c i)).indicator (t i) y) = (fun _ => (1 : ℝ)) y := by
    filter_upwards [ae_restrict_mem (c k).domain.isOpen.measurableSet] with y hy
    have h := surfaceChart_partition_sum c hc ρ hρ (fun _ => (1 : ℝ)) k hy
    simpa only [mul_one] using h
  have hfk : IntegrableOn (f k) ((c k).domain : Set ChartPlane) :=
    integrableOn_domain_of_continuousOn_coordinateClosure c hc k (hf k)
  have hint (i : ι) : IntegrableOn (fun y => t i y * f k y) ((c k).overlapInterior (c i)) := by
    have ht : ContinuousOn (t i) (c k).coordinateClosure :=
      (ρ i).contMDiff.continuous.comp_continuousOn (c k).continuousOn_coordinateClosure_inverse
    exact (integrableOn_domain_of_continuousOn_coordinateClosure c hc k (ht.mul (hf k))).mono_set
      ((c k).overlapInterior_subset_domain (c i) (hc k))
  have hsum := (integral_finite_partition volume ((c k).domain : Set ChartPlane)
    (fun i => (c k).overlapInterior (c i)) t (f k) (fun _ => (1 : ℝ))
    (fun i => hOm k i) (fun i => (c k).overlapInterior_subset_domain (c i) (hc k))
    hpart hint).2
  simp only [one_mul] at hsum
  unfold surfaceFormIntegral
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrestrict i, htransport i]

/-- `∫_M dh ∧ dl`, read with the partition `ρ`. -/
def surfaceWedgeIntegral (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (h l : M → ℝ) : ℝ :=
  surfaceFormIntegral (c := c) ρ fun i q =>
    covectorWedge (surfaceChartCovector h (c i) q) (surfaceChartCovector l (c i) q)

omit [Fintype ι] in
include hc in
theorem continuousOn_covectorWedge {h l : M → ℝ}
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l) (i : ι) :
    ContinuousOn (fun q => covectorWedge (surfaceChartCovector h (c i) q)
      (surfaceChartCovector l (c i) q)) (c i).coordinateClosure := by
  have H := surfaceChartCovector_continuousOn h hh (c i) (hc i)
  have L := surfaceChartCovector_continuousOn l hl (c i) (hc i)
  have H0 := (continuous_apply (0 : Fin 2)).comp_continuousOn H
  have H1 := (continuous_apply (1 : Fin 2)).comp_continuousOn H
  have L0 := (continuous_apply (0 : Fin 2)).comp_continuousOn L
  have L1 := (continuous_apply (1 : Fin 2)).comp_continuousOn L
  exact (H0.mul L1).sub (H1.mul L0)

omit [Fintype ι] in
include hc horient in
/-- The wedge coefficient of two smooth functions is a scalar density. -/
theorem covectorWedge_change_coordinates {h l : M → ℝ}
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l)
    (i j : ι) (x : ChartPlane) (hx : x ∈ (c i).overlapInterior (c j)) :
    covectorWedge (surfaceChartCovector h (c j) ((c i).coordinateChange (c j) x))
        (surfaceChartCovector l (c j) ((c i).coordinateChange (c j) x)) =
      (fderiv ℝ ((c i).coordinateChange (c j)) x).det⁻¹ *
        covectorWedge (surfaceChartCovector h (c i) x) (surfaceChartCovector l (c i) x) := by
  have hxi : x ∈ (c i).domain := (c i).overlapInterior_subset_domain (c j) (hc i) hx
  have hy : (c i).coordinateChange (c j) x ∈ (c j).domain :=
    (c j).overlapInterior_subset_domain (c i) (hc j)
      ((c i).coordinateChange_image_overlapInterior (c j) ▸ mem_image_of_mem _ hx)
  have Hh := DirichletHolder.smoothChartCovector_change_coordinates c hc horient hh i j x hx
  have Hl := DirichletHolder.smoothChartCovector_change_coordinates c hc horient hl i j x hx
  dsimp only at Hh Hl
  have e1 : ((toSobolevChartFamily c hc horient).transition i j).toFun x =
      (c i).coordinateChange (c j) x := rfl
  rw [e1, DirichletHolder.smoothChartCovector_eq_of_mem_domain c hc hh hy,
    DirichletHolder.smoothChartCovector_eq_of_mem_domain c hc hh hxi] at Hh
  rw [e1, DirichletHolder.smoothChartCovector_eq_of_mem_domain c hc hl hy,
    DirichletHolder.smoothChartCovector_eq_of_mem_domain c hc hl hxi] at Hl
  rw [Hh, Hl, covectorWedge_mulVec, det_transpose, det_nonsing_inv,
    OrientedChartOverlap.jacobianMatrix_det, Ring.inverse_eq_inv']
  rfl

include hc in
/-- The wedge integral is additive over the partition pieces `ρₖ h` of `h`. -/
theorem surfaceWedgeIntegral_eq_sum_partition
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) {h l : M → ℝ}
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l) :
    surfaceWedgeIntegral (c := c) ρ h l =
      ∑ k, surfaceWedgeIntegral (c := c) ρ (fun x => ρ k x * h x) l := by
  have hψ (k : ι) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => ρ k x * h x) :=
    (ρ k).contMDiff.mul hh
  unfold surfaceWedgeIntegral surfaceFormIntegral
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hρc : ContinuousOn (fun q => ρ i ((c i).coordinates.symm q)) (c i).coordinateClosure :=
    (ρ i).contMDiff.continuous.comp_continuousOn (c i).continuousOn_coordinateClosure_inverse
  have hI (k : ι) : IntegrableOn (fun q => ρ i ((c i).coordinates.symm q) *
      covectorWedge (surfaceChartCovector (fun x => ρ k x * h x) (c i) q)
        (surfaceChartCovector l (c i) q)) ((c i).domain : Set ChartPlane) :=
    integrableOn_domain_of_continuousOn_coordinateClosure c hc i
      (hρc.mul (continuousOn_covectorWedge hc (hψ k) hl i))
  simp only
  rw [← integral_finsetSum _ fun k _ => hI k]
  refine setIntegral_congr_fun (c i).domain.isOpen.measurableSet fun q hq => ?_
  rw [surfaceChartCovector_eq_sum_partition c hc ρ hh hq, covectorWedge_sum_left,
    Finset.mul_sum]

/-- The rotated gradient `(∂₁l, -∂₀l)`, whose pairing with `∇v` is the
wedge coefficient. -/
def wedgeMatrix : Mat₂ := !![0, 1; -1, 0]

theorem dotProduct_wedgeMatrix (ξ η : Covector) :
    ξ ⬝ᵥ wedgeMatrix *ᵥ η = covectorWedge ξ η := by
  simp only [wedgeMatrix, covectorWedge, mulVec, dotProduct, Fin.sum_univ_two]
  simp
  ring

omit [Fintype ι] in
include hc in
set_option maxHeartbeats 1000000 in
/-- **Chart Stokes for `d(ψ dl)`.** If `ψ` is smooth with topological support
in the source of chart `k`, then
`∫ dψ ∧ dl = -∫ ψ ∂₁l` over the flat face of chart `k`. -/
theorem chart_wedge_eq_boundary [CompactSpace M] {l ψ : M → ℝ}
    (hl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l) (hψ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ψ)
    (k : ι) (hψs : tsupport ψ ⊆ (c k).source) :
    (∫ q in ((c k).domain : Set ChartPlane),
        covectorWedge (surfaceChartCovector ψ (c k) q) (surfaceChartCovector l (c k) q)) =
      -∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ψ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          surfaceChartCovector l (c k) (chartProductCoordinates.symm (0, y)) 1 := by
  let U : Set ChartPlane := ball (c k).center.val (c k).radius
  let L : ChartPlane → ℝ := l ∘ (c k).coordinates.symm
  let Φ : ChartPlane → Covector := fun x => wedgeMatrix *ᵥ surfaceChartCovector l (c k) x
  have hmem (q : ChartPlane) (hq : q ∈ U) (h0 : 0 ≤ q 0) :
      ∃ x ∈ (c k).source, (c k).coordinates x = q := by
    let z : EuclideanHalfSpace 2 := ⟨q, h0⟩
    have hz : z ∈ (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) ⁻¹'
        ball (c k).center.val (c k).radius := hq
    have hzt := (c k).closedBall_subset_target (ball_subset_closedBall hz)
    refine ⟨(c k).chart.symm z, ⟨z, hz, rfl⟩, ?_⟩
    change (𝓡∂ 2) ((c k).chart ((c k).chart.symm z)) = q
    rw [(c k).chart.right_inv hzt]
    rfl
  have hleft (x : M) (hx : x ∈ (c k).source) :
      (c k).coordinates.symm ((c k).coordinates x) = x :=
    (c k).coordinates.left_inv (by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c k).source_subset hx)
  have hsub : U ∩ {q | 0 ≤ q 0} ⊆ (c k).coordinateClosure := by
    rintro q ⟨hq, h0⟩
    obtain ⟨x, hx, rfl⟩ := hmem q hq h0
    exact ⟨x, subset_closure hx, rfl⟩
  let K : Set ChartPlane := (c k).coordinates '' tsupport ψ
  have hK : IsCompact K :=
    (isClosed_tsupport ψ).isCompact.image_of_continuousOn
      ((c k).chart.continuousOn_extend.mono (by
        rw [OpenPartialHomeomorph.extend_source]; exact hψs.trans (c k).source_subset))
  have hKU : K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hψs hx
    have hzt := (c k).closedBall_subset_target (ball_subset_closedBall hz)
    change (𝓡∂ 2) ((c k).chart ((c k).chart.symm z)) ∈ U
    rw [(c k).chart.right_inv hzt]
    exact hz
  have hvK : ∀ q ∈ U, 0 ≤ q 0 → q ∉ K → (ψ ∘ (c k).coordinates.symm) q = 0 := by
    intro q hq h0 hqK
    obtain ⟨x, hx, rfl⟩ := hmem q hq h0
    rw [Function.comp_apply, hleft x hx]
    exact image_eq_zero_of_notMem_tsupport fun h => hqK ⟨x, h, rfl⟩
  have hv : ContinuousOn (ψ ∘ (c k).coordinates.symm) (U ∩ {q | 0 ≤ q 0}) :=
    (hψ.continuous.comp_continuousOn (c k).continuousOn_coordinateClosure_inverse).mono hsub
  have hΦc : ContinuousOn Φ (c k).coordinateClosure :=
    (continuous_const.matrix_mulVec continuous_id).comp_continuousOn
      (surfaceChartCovector_continuousOn l hl (c k) (hc k))
  -- `Φ` is `(∂₁L, -∂₀L)` on the open half-ball
  have hΦev (q : ChartPlane) (hqd : q ∈ (c k).domain) (m : Fin 2) :
      (fun x => Φ x m) =ᶠ[𝓝 q] fun x =>
        wedgeMatrix m 0 * fderiv ℝ L x (EuclideanSpace.single 0 1) +
          wedgeMatrix m 1 * fderiv ℝ L x (EuclideanSpace.single 1 1) := by
    filter_upwards [(c k).domain.isOpen.mem_nhds hqd] with x hx
    simp only [Φ, mulVec, dotProduct, Fin.sum_univ_two, L,
      surfaceChartCovector_eq_fderiv c hc hl hx]
  have hLd (q : ChartPlane) (hqd : q ∈ (c k).domain) : ContDiffAt ℝ ∞ L q :=
    ((c k).coordinateWeight_contDiffOn_bounds (hc k) hl).1.contDiffAt
      ((c k).domain.isOpen.mem_nhds hqd)
  have hfd (q : ChartPlane) (hqd : q ∈ (c k).domain) :
      DifferentiableAt ℝ (fderiv ℝ L) q :=
    ((hLd q hqd).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hΦd : ∀ q ∈ U, 0 < q 0 → ∀ m, DifferentiableAt ℝ (fun x => Φ x m) q := by
    intro q hq h0 m
    have hqd : q ∈ (c k).domain := ⟨hq, h0⟩
    refine DifferentiableAt.congr_of_eventuallyEq ?_ (hΦev q hqd m)
    exact ((hfd q hqd).clm_apply (differentiableAt_const _)).const_mul _ |>.add
      (((hfd q hqd).clm_apply (differentiableAt_const _)).const_mul _)
  have hdiv : ∀ q ∈ (c k).domain, chartDivergence Φ q = 0 := by
    intro q hqd
    have hsymm := (hLd q hqd).isSymmSndFDerivAt (by simp)
    have hD (m : Fin 2) : fderiv ℝ (fun x => Φ x m) q =
        wedgeMatrix m 0 • (fderiv ℝ (fderiv ℝ L) q).flip (EuclideanSpace.single 0 1) +
          wedgeMatrix m 1 • (fderiv ℝ (fderiv ℝ L) q).flip (EuclideanSpace.single 1 1) := by
      rw [(hΦev q hqd m).fderiv_eq]
      have h0 := (hfd q hqd).hasFDerivAt.clm_apply (hasFDerivAt_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) q)
      have h1 := (hfd q hqd).hasFDerivAt.clm_apply (hasFDerivAt_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) q)
      refine ((h0.const_mul (wedgeMatrix m 0)).add (h1.const_mul (wedgeMatrix m 1))).fderiv.trans ?_
      ext v
      simp
    simp only [chartDivergence, Fin.sum_univ_two, hD]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul, wedgeMatrix]
    simp
    rw [hsymm.eq]
    ring
  have hUH : MeasurableSet (U ∩ {q : ChartPlane | 0 < q 0}) :=
    (c k).domain.isOpen.measurableSet
  have hint₁ : IntegrableOn (fun q => surfaceChartCovector ψ (c k) q ⬝ᵥ Φ q)
      (U ∩ {q | 0 < q 0}) := by
    have h := integrableOn_domain_of_continuousOn_coordinateClosure c hc k
      (continuousOn_covectorWedge hc hψ hl k)
    exact h.congr_fun (fun q _ => by simp only [Φ, dotProduct_wedgeMatrix]) hUH
  have hint₂ : IntegrableOn (fun q => (ψ ∘ (c k).coordinates.symm) q * chartDivergence Φ q)
      (U ∩ {q | 0 < q 0}) :=
    (integrableOn_zero (μ := volume)).congr_fun
      (fun q hq => by rw [show chartDivergence Φ q = 0 from hdiv q hq, mul_zero]) hUH
  have hgreen := chartHalfBall_green_of_gradient isOpen_ball hK hKU
    (ψ ∘ (c k).coordinates.symm) Φ (surfaceChartCovector ψ (c k)) hvK hv
    (hΦc.mono hsub)
    (fun q hq h0 => differentiableAt_coordinateReading c hc hψ (show q ∈ (c k).domain from ⟨hq, h0⟩))
    hΦd
    (fun q hq h0 m => (surfaceChartCovector_eq_fderiv c hc hψ
      (show q ∈ (c k).domain from ⟨hq, h0⟩) m).symm)
    hint₁ hint₂
  have hzero : (∫ q in U ∩ {q | 0 < q 0}, (ψ ∘ (c k).coordinates.symm) q * chartDivergence Φ q) = 0 := by
    rw [setIntegral_congr_fun hUH (g := fun _ => (0 : ℝ))
        (fun q hq => by rw [show chartDivergence Φ q = 0 from hdiv q hq, mul_zero]),
      integral_zero]
  rw [hzero, add_zero] at hgreen
  have hlhs : (∫ q in ((c k).domain : Set ChartPlane),
      covectorWedge (surfaceChartCovector ψ (c k) q) (surfaceChartCovector l (c k) q)) =
      ∫ q in U ∩ {q | 0 < q 0}, surfaceChartCovector ψ (c k) q ⬝ᵥ Φ q := by
    simp only [Φ, dotProduct_wedgeMatrix]
    rfl
  rw [hlhs, hgreen]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Φ, Function.comp_apply, mulVec, dotProduct, Fin.sum_univ_two, wedgeMatrix]
  simp

omit [T2Space M] [Fintype ι] [IsManifold (𝓡∂ 2) ∞ M] in
theorem surfaceChartCovector_eq_zero_of_notMem_tsupport (d : RelativelyCompactSurfaceChart M)
    (f : M → ℝ) (q : ChartPlane) (hq : d.coordinates.symm q ∉ tsupport f) :
    surfaceChartCovector f d q = 0 := by
  have hzero : f =ᶠ[𝓝 (d.coordinates.symm q)] (fun _ => (0 : ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hq
  have hD := hzero.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))
  funext m
  change ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (d.coordinates.symm q)).comp _)
    (EuclideanSpace.basisFun (Fin 2) ℝ m) = 0
  rw [hD, mfderiv_const]
  rfl

omit [T2Space M] [Fintype ι] in
include hc in
/-- A function supported in the source of chart `k` has zero covector in
chart `i` away from the overlap with chart `k`. -/
theorem surfaceChartCovector_eq_zero_off_overlap {ψ : M → ℝ} {k : ι}
    (hψs : tsupport ψ ⊆ (c k).source) (i : ι) {q : ChartPlane} (hdom : q ∈ (c i).domain)
    (hno : q ∉ (c i).overlapInterior (c k)) :
    surfaceChartCovector ψ (c i) q = 0 := by
  apply surfaceChartCovector_eq_zero_of_notMem_tsupport
  intro hs
  have hx := hψs hs
  change q ∈ ((c i).domain : Set ChartPlane) at hdom
  rw [← (c i).coordinates_image_source_interior (hc i)] at hdom
  obtain ⟨x, ⟨hxi, hxI⟩, rfl⟩ := hdom
  have hxs : x ∈ (c i).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hxi
  rw [(c i).coordinates.left_inv hxs] at hx
  exact hno ⟨x, ⟨⟨hxi, hx⟩, hxI⟩, rfl⟩

include hc horient in
/-- **Stokes for `d(h dl)` on the bordered surface.** For smooth `h, l`,
`∫_M dh ∧ dl = -∑ₖ ∫ ρₖ h ∂₁l` over the flat chart faces. The first
coordinate of `chartProductCoordinates` is the inward normal, so the
boundary orientation of `∂M` is `-e₁` and this is `∫_{∂M} h dl`. -/
theorem surfaceWedgeIntegral_eq_boundary [CompactSpace M]
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {h l : M → ℝ} (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l) :
    surfaceWedgeIntegral (c := c) ρ h l =
      -∑ k, ∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ρ k ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          h ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          surfaceChartCovector l (c k) (chartProductCoordinates.symm (0, y)) 1 := by
  have hψ (k : ι) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => ρ k x * h x) :=
    (ρ k).contMDiff.mul hh
  rw [surfaceWedgeIntegral_eq_sum_partition hc ρ hh hl, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hψs : tsupport (fun x => ρ k x * h x) ⊆ (c k).source :=
    (tsupport_mul_subset_left).trans (hρ k)
  unfold surfaceWedgeIntegral
  rw [surfaceFormIntegral_eq_single_chart hc horient ρ hρ _
    (fun i => continuousOn_covectorWedge hc (hψ k) hl i)
    (fun i j x hx => covectorWedge_change_coordinates hc horient (hψ k) hl i j x hx) k
    (fun i q hq hno => by
      rw [surfaceChartCovector_eq_zero_off_overlap hc hψs i hq hno]
      simp [covectorWedge]),
    chart_wedge_eq_boundary hc hl (hψ k) k hψs]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceFormIntegral_eq_single_chart
#print axioms PLaplaceGenus.covectorWedge_change_coordinates
#print axioms PLaplaceGenus.surfaceWedgeIntegral_eq_sum_partition
#print axioms PLaplaceGenus.chart_wedge_eq_boundary
#print axioms PLaplaceGenus.surfaceWedgeIntegral_eq_boundary
