import HolomorphicTraceEnergyStokes
import ConformalInteriorHolomorphic

/-!
# Energy identity for the transfer of a holomorphic trace (Lemma 9)

Conventions. Chart covectors are `surfaceChartCovector`; the first coordinate
of `chartProductCoordinates` is the inward normal, the flat face of chart `k`
is `q₀ = 0`, and the positive boundary tangent is `-e₁`.

* `chartHodgeStar N ξ = R (N ξ)` with `R = conformalRotation` (rotation by a
  right angle) is the Hodge star of the conformal structure of the
  determinant-one density `N` on chart covectors:
  `⋆⋆ξ = -ξ` and `ξ ∧ ⋆ξ = ⟨Nξ, ξ⟩ dq₀ ∧ dq₁`
  (`chartHodgeStar_chartHodgeStar`, `covectorWedge_chartHodgeStar`).
* `surfaceHodgeDefect N ρ h l = ∫_M |dl - ⋆dh|²_N`, and
  `surfaceHodgeDefect_eq` : it equals
  `∫⟨N∇l,∇l⟩ + ∫⟨N∇h,∇h⟩ - 2 ∫ dh ∧ dl`.
* `holomorphicTrace_energy` : for `N`-harmonic smooth `h, l` with the
  boundary relations `(⋆dh)|∂ = dl|∂` and `(⋆dl)|∂ = -dh|∂`, written on each
  flat face as `(N∇h)₀ = ∂₁l` and `(N∇l)₀ = -∂₁h`, all three integrals equal
  `I = ∫_{∂M} h dl = -∑ₖ ∫ ρₖ h ∂₁l`, so the defect vanishes.
* `chartHodgeStar_eq_of_surfaceHodgeDefect_eq_zero` : zero defect gives
  `∇l = ⋆∇h` in every chart where the partition weight is positive.
* `mdifferentiableAt_of_chartHodgeStar` and `holomorphicTrace_mdifferentiable` :
  then `h + i l` is holomorphic on the conformal interior.

Since `(⋆dh)|∂ = dw|∂` and `l|∂ = w|∂` give `(⋆dh)|∂ = dl|∂` (and likewise
for `u`), the boundary hypotheses are stated with `h` and `l` only.
-/

open Set MeasureTheory TopologicalSpace Matrix TauCeti Filter Metric
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

/-! ### Pointwise algebra -/

/-- The Hodge star of the conformal structure of `N` on chart covectors. -/
def chartHodgeStar (N : Mat₂) (ξ : Covector) : Covector := conformalRotation *ᵥ (N *ᵥ ξ)

theorem mulVec_two (A : Mat₂) (v : Covector) (m : Fin 2) :
    (A *ᵥ v) m = A m 0 * v 0 + A m 1 * v 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

theorem dotProduct_two (v w : Covector) : v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 := by
  simp [dotProduct, Fin.sum_univ_two]

theorem chartHodgeStar_zero (N : Mat₂) (ξ : Covector) :
    chartHodgeStar N ξ 0 = -(N 1 0 * ξ 0 + N 1 1 * ξ 1) := by
  simp [chartHodgeStar, conformalRotation, mulVec, dotProduct, Fin.sum_univ_two]

theorem chartHodgeStar_one (N : Mat₂) (ξ : Covector) :
    chartHodgeStar N ξ 1 = N 0 0 * ξ 0 + N 0 1 * ξ 1 := by
  simp [chartHodgeStar, conformalRotation, mulVec, dotProduct, Fin.sum_univ_two]

theorem covectorWedge_chartHodgeStar {N : Mat₂} (hs : N 1 0 = N 0 1) (ξ : Covector) :
    covectorWedge ξ (chartHodgeStar N ξ) = ξ ⬝ᵥ N *ᵥ ξ := by
  simp only [covectorWedge, chartHodgeStar_zero, chartHodgeStar_one, dotProduct_two, mulVec_two, hs]
  ring

theorem chartHodgeStar_chartHodgeStar {N : Mat₂} (hs : N 1 0 = N 0 1) (hdet : N.det = 1)
    (ξ : Covector) : chartHodgeStar N (chartHodgeStar N ξ) = -ξ := by
  rw [det_fin_two, hs] at hdet
  funext m
  fin_cases m
  · show chartHodgeStar N (chartHodgeStar N ξ) 0 = -ξ 0
    simp only [chartHodgeStar_zero, chartHodgeStar_one, hs]
    linear_combination (-ξ 0) * hdet
  · show chartHodgeStar N (chartHodgeStar N ξ) 1 = -ξ 1
    simp only [chartHodgeStar_zero, chartHodgeStar_one, hs]
    linear_combination (-ξ 1) * hdet

theorem hodgeDefect_pointwise {N : Mat₂} (hs : N 1 0 = N 0 1) (hdet : N.det = 1)
    (ξ η : Covector) :
    (η - chartHodgeStar N ξ) ⬝ᵥ N *ᵥ (η - chartHodgeStar N ξ) =
      η ⬝ᵥ N *ᵥ η + ξ ⬝ᵥ N *ᵥ ξ - 2 * covectorWedge ξ η := by
  rw [det_fin_two, hs] at hdet
  simp only [dotProduct_two, mulVec_two, Pi.sub_apply, chartHodgeStar_zero, chartHodgeStar_one,
    covectorWedge, hs]
  linear_combination (N 0 0 * ξ 0 ^ 2 + 2 * N 0 1 * ξ 0 * ξ 1 + N 1 1 * ξ 1 ^ 2 -
    2 * ξ 0 * η 1 + 2 * ξ 1 * η 0) * hdet

/-- If the second row of `Q` is the Hodge star of its first row, then `Q`
commutes with the conformal structure `N R`. -/
theorem rotation_commute_of_hodgeStar {Q N : Mat₂} (hs : N 1 0 = N 0 1) (hdet : N.det = 1)
    (hrow : (fun j => Q 1 j) = chartHodgeStar N (fun j => Q 0 j)) :
    Q * (N * conformalRotation) = conformalRotation * Q := by
  rw [det_fin_two, hs] at hdet
  have h0 := congrFun hrow 0
  have h1 := congrFun hrow 1
  simp only [chartHodgeStar_zero, chartHodgeStar_one, hs] at h0 h1
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, conformalRotation, h0, h1, hs] <;>
    first
    | ring1
    | linear_combination (Q 0 0) * hdet
    | linear_combination (Q 0 1) * hdet

theorem mat_symm_of_posDef {N : Mat₂} (hN : N.PosDef) : N 1 0 = N 0 1 := by
  have hT : Nᵀ = N := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hN.isHermitian
  have := congrFun (congrFun hT 0) 1
  simpa using this

/-! ### The normalized density as a conductivity density -/

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

omit [Fintype ι] in
/-- The determinant-one part `N = normalizedDensity C` of a smooth conductivity
density, as a conductivity density up to the boundary. -/
def SurfaceConductivityDensity.normalized (C : SurfaceConductivityDensity c)
    (hC : C.IsSmooth c) (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det) :
    SurfaceConductivityDensity c where
  coeff i q := normalizedDensity (C.coeff i q)
  continuousOn i :=
    continuousOn_pi.2 fun k => continuousOn_pi.2 fun l =>
      (hC.normalized_contDiffOn i k l).continuousOn
  posDef i q hq := (C.splitting i hq).2.2.1
  change_coordinates i j q hq := by
    dsimp only
    rw [C.change_coordinates i j q hq,
      normalizedDensity_change_coordinates (overlap_jacobian_det_pos hc horient hq)]

omit [Fintype ι] in
theorem SurfaceConductivityDensity.normalized_isSmooth (C : SurfaceConductivityDensity c)
    (hC : C.IsSmooth c) : (C.normalized hC hc horient).IsSmooth c :=
  fun i k l => hC.normalized_contDiffOn i k l

omit [Fintype ι] in
theorem SurfaceConductivityDensity.normalized_det (C : SurfaceConductivityDensity c)
    (hC : C.IsSmooth c) (i : ι) (q : ChartPlane) (hq : q ∈ (c i).coordinateClosure) :
    ((C.normalized hC hc horient).coeff i q).det = 1 :=
  (C.splitting i hq).2.2.2

/-! ### The energy of `dl - ⋆dh` -/

/-- `∫_M |dl - ⋆dh|²_N`, read with the partition `ρ`. -/
def surfaceHodgeDefect (N : SurfaceConductivityDensity c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (h l : M → ℝ) : ℝ :=
  surfaceFormIntegral (c := c) ρ fun i q =>
    (surfaceChartCovector l (c i) q - chartHodgeStar (N.coeff i q) (surfaceChartCovector h (c i) q)) ⬝ᵥ
      N.coeff i q *ᵥ
        (surfaceChartCovector l (c i) q - chartHodgeStar (N.coeff i q) (surfaceChartCovector h (c i) q))

omit [Fintype ι] in
include hc in
theorem continuousOn_hodgeDefect (N : SurfaceConductivityDensity c) {h l : M → ℝ}
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l) (i : ι) :
    ContinuousOn (fun q =>
      (surfaceChartCovector l (c i) q - chartHodgeStar (N.coeff i q) (surfaceChartCovector h (c i) q)) ⬝ᵥ
        N.coeff i q *ᵥ
          (surfaceChartCovector l (c i) q - chartHodgeStar (N.coeff i q) (surfaceChartCovector h (c i) q)))
      (c i).coordinateClosure := by
  have H := surfaceChartCovector_continuousOn h hh (c i) (hc i)
  have L := surfaceChartCovector_continuousOn l hl (c i) (hc i)
  have hN := N.continuousOn i
  have hm : Continuous (fun p : Mat₂ × Covector => chartHodgeStar p.1 p.2) :=
    continuous_const.matrix_mulVec (continuous_fst.matrix_mulVec continuous_snd)
  have hNH : ContinuousOn (fun q => (N.coeff i q, surfaceChartCovector h (c i) q))
      (c i).coordinateClosure := hN.prodMk H
  have hstar := hm.comp_continuousOn hNH
  have hζ := L.sub hstar
  have hd : Continuous (fun p : Covector × Mat₂ => p.1 ⬝ᵥ p.2 *ᵥ p.1) :=
    continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)
  have hp := hζ.prodMk hN
  have hfin := hd.comp_continuousOn hp
  exact hfin

include hc in
/-- **Energy splitting.** For a determinant-one density `N`,
`∫|dl - ⋆dh|²_N = ∫⟨N∇l,∇l⟩ + ∫⟨N∇h,∇h⟩ - 2 ∫ dh ∧ dl`. -/
theorem surfaceHodgeDefect_eq (N : SurfaceConductivityDensity c)
    (hN1 : ∀ i, ∀ q ∈ (c i).coordinateClosure, (N.coeff i q).det = 1)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) {h l : M → ℝ}
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l) :
    surfaceHodgeDefect N ρ h l =
      smoothSurfaceDensityFlux N ρ l l + smoothSurfaceDensityFlux N ρ h h -
        2 * surfaceWedgeIntegral (c := c) ρ h l := by
  unfold surfaceHodgeDefect smoothSurfaceDensityFlux surfaceWedgeIntegral surfaceFormIntegral
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hρc : ContinuousOn (fun q => ρ i ((c i).coordinates.symm q)) (c i).coordinateClosure :=
    (ρ i).contMDiff.continuous.comp_continuousOn (c i).continuousOn_coordinateClosure_inverse
  have iL := integrableOn_domain_of_continuousOn_coordinateClosure c hc i
    (continuousOn_weighted_densityPairing c hc N (ρ i) (ρ i).contMDiff.continuous hl hl i)
  have iH := integrableOn_domain_of_continuousOn_coordinateClosure c hc i
    (continuousOn_weighted_densityPairing c hc N (ρ i) (ρ i).contMDiff.continuous hh hh i)
  have iW := integrableOn_domain_of_continuousOn_coordinateClosure c hc i
    (hρc.mul (continuousOn_covectorWedge hc hh hl i))
  have iLH : IntegrableOn (fun q =>
      ρ i ((c i).coordinates.symm q) *
        (surfaceChartCovector l (c i) q ⬝ᵥ N.coeff i q *ᵥ surfaceChartCovector l (c i) q) +
      ρ i ((c i).coordinates.symm q) *
        (surfaceChartCovector h (c i) q ⬝ᵥ N.coeff i q *ᵥ surfaceChartCovector h (c i) q))
      ((c i).domain : Set ChartPlane) := iL.add iH
  have iW2 : IntegrableOn (fun q => 2 * (ρ i ((c i).coordinates.symm q) *
      covectorWedge (surfaceChartCovector h (c i) q) (surfaceChartCovector l (c i) q)))
      ((c i).domain : Set ChartPlane) := iW.const_mul 2
  rw [← integral_add iL iH, ← integral_const_mul]
  refine Eq.trans ?_ (integral_sub iLH iW2)
  refine setIntegral_congr_fun (c i).domain.isOpen.measurableSet fun q hq => ?_
  have hq' := (c i).domain_subset_coordinateClosure (hc i) hq
  simp only
  rw [hodgeDefect_pointwise (mat_symm_of_posDef (N.posDef i q hq')) (hN1 i q hq')]
  ring

variable [CompactSpace M]

include hc horient in
/-- **The three energy identities of Lemma 9.** Let `N` be a smooth
determinant-one density and `h, l` smooth and `N`-harmonic. Suppose that on
every flat chart face `(N∇h)₀ = ∂₁l` and `(N∇l)₀ = -∂₁h`, the chart form of
`(⋆dh)|∂ = dl|∂` and `(⋆dl)|∂ = -dh|∂`. With
`I = -∑ₖ ∫ ρₖ h ∂₁l = ∫_{∂M} h dl`,
`∫⟨N∇h,∇h⟩ = I`, `∫⟨N∇l,∇l⟩ = I`, `∫ dh ∧ dl = I`, and so
`∫ |dl - ⋆dh|²_N = 0`. -/
theorem holomorphicTrace_energy (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    (hN1 : ∀ i, ∀ q ∈ (c i).coordinateClosure, (N.coeff i q).det = 1)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {h l : M → ℝ} (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l)
    (hdivh : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => N.coeff k x *ᵥ surfaceChartCovector h (c k) x) q = 0)
    (hdivl : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => N.coeff k x *ᵥ surfaceChartCovector l (c k) x) q = 0)
    (hbh : ∀ k (y : ℝ), chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius →
      (N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
        surfaceChartCovector h (c k) (chartProductCoordinates.symm (0, y))) 0 =
        surfaceChartCovector l (c k) (chartProductCoordinates.symm (0, y)) 1)
    (hbl : ∀ k (y : ℝ), chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius →
      (N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
        surfaceChartCovector l (c k) (chartProductCoordinates.symm (0, y))) 0 =
        -surfaceChartCovector h (c k) (chartProductCoordinates.symm (0, y)) 1) :
    let I := -∑ k, ∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ρ k ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          h ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          surfaceChartCovector l (c k) (chartProductCoordinates.symm (0, y)) 1
    smoothSurfaceDensityFlux N ρ h h = I ∧ smoothSurfaceDensityFlux N ρ l l = I ∧
      surfaceWedgeIntegral (c := c) ρ h l = I ∧ surfaceHodgeDefect N ρ h l = 0 := by
  intro I
  have hS (k : ι) : MeasurableSet
      {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius} :=
    (isOpen_ball.preimage (chartProductCoordinates.symm.continuous.comp
      (continuous_const.prodMk continuous_id))).measurableSet
  have hW : surfaceWedgeIntegral (c := c) ρ h l = I :=
    surfaceWedgeIntegral_eq_boundary hc horient ρ hρ hh hl
  have hH : smoothSurfaceDensityFlux N ρ h h = I := by
    rw [smoothSurfaceDensityFlux_eq_boundaryPairing hc horient N hN ρ hρ hh hh hdivh]
    congr 1
    refine Finset.sum_congr rfl fun k _ => setIntegral_congr_fun (hS k) fun y hy => ?_
    rw [hbh k y hy]
  have hL : smoothSurfaceDensityFlux N ρ l l = I := by
    rw [smoothSurfaceDensityFlux_eq_boundaryPairing hc horient N hN ρ hρ hl hl hdivl, ← hW]
    have hW' := surfaceWedgeIntegral_eq_boundary hc horient ρ hρ hl hh
    have hanti : surfaceWedgeIntegral (c := c) ρ l h = -surfaceWedgeIntegral (c := c) ρ h l := by
      unfold surfaceWedgeIntegral surfaceFormIntegral
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only
      rw [covectorWedge_comm]
      ring
    rw [← neg_neg (surfaceWedgeIntegral (c := c) ρ h l), ← hanti, hW']
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_neg]
    refine setIntegral_congr_fun (hS k) fun y hy => ?_
    rw [hbl k y hy]
    ring
  refine ⟨hH, hL, hW, ?_⟩
  rw [surfaceHodgeDefect_eq hc N hN1 ρ hh hl, hH, hL, hW]
  ring

omit [CompactSpace M] in
include hc in
/-- **Zero defect gives `dl = ⋆dh`.** If `∫|dl - ⋆dh|²_N = 0`, then in every
chart `i`, at every interior point where `ρᵢ > 0`, `∇l = ⋆∇h`. -/
theorem chartHodgeStar_eq_of_surfaceHodgeDefect_eq_zero (N : SurfaceConductivityDensity c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) {h l : M → ℝ}
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l)
    (h0 : surfaceHodgeDefect N ρ h l = 0) (i : ι) {q : ChartPlane} (hq : q ∈ (c i).domain)
    (hρq : 0 < ρ i ((c i).coordinates.symm q)) :
    surfaceChartCovector l (c i) q = chartHodgeStar (N.coeff i q) (surfaceChartCovector h (c i) q) := by
  let ζ : ι → ChartPlane → Covector := fun j x =>
    surfaceChartCovector l (c j) x - chartHodgeStar (N.coeff j x) (surfaceChartCovector h (c j) x)
  let g : ι → ChartPlane → ℝ := fun j x =>
    ρ j ((c j).coordinates.symm x) * (ζ j x ⬝ᵥ N.coeff j x *ᵥ ζ j x)
  have hgc (j : ι) : ContinuousOn (g j) (c j).coordinateClosure :=
    ((ρ j).contMDiff.continuous.comp_continuousOn (c j).continuousOn_coordinateClosure_inverse).mul
      (continuousOn_hodgeDefect hc N hh hl j)
  have hg0 (j : ι) : ∀ x ∈ (c j).domain, 0 ≤ g j x := by
    intro x hx
    have hx' := (c j).domain_subset_coordinateClosure (hc j) hx
    refine mul_nonneg (ρ.nonneg j _) ?_
    simpa using (N.posDef j x hx').posSemidef.dotProduct_mulVec_nonneg (ζ j x)
  have hint (j : ι) : IntegrableOn (g j) ((c j).domain : Set ChartPlane) :=
    integrableOn_domain_of_continuousOn_coordinateClosure c hc j (hgc j)
  have hnn (j : ι) : 0 ≤ ∫ x in ((c j).domain : Set ChartPlane), g j x :=
    setIntegral_nonneg (c j).domain.isOpen.measurableSet (hg0 j)
  have hsum : ∑ j, ∫ x in ((c j).domain : Set ChartPlane), g j x = 0 := h0
  have hi : ∫ x in ((c i).domain : Set ChartPlane), g i x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).1 hsum i (Finset.mem_univ i)
  have hgq : g i q = 0 := by
    by_contra hne
    have hpos : 0 < g i q := lt_of_le_of_ne (hg0 i q hq) (Ne.symm hne)
    have hdom : ((c i).domain : Set ChartPlane) ∈ 𝓝 q := (c i).domain.isOpen.mem_nhds hq
    have hcont : ContinuousAt (g i) q :=
      ((hgc i).mono ((c i).domain_subset_coordinateClosure (hc i))).continuousAt hdom
    have hev : ∀ᶠ x in 𝓝 q, 0 < g i x := hcont.eventually (lt_mem_nhds hpos)
    have hmem : Function.support (g i) ∩ ((c i).domain : Set ChartPlane) ∈ 𝓝 q :=
      inter_mem (hev.mono fun x hx => hx.ne') hdom
    have hμ : 0 < (volume : Measure ChartPlane) (Function.support (g i) ∩ (c i).domain) :=
      Measure.measure_pos_of_mem_nhds _ hmem
    have := (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem (c i).domain.isOpen.measurableSet (hg0 i)) (hint i)).2 hμ
    exact this.ne' hi
  have hq' := (c i).domain_subset_coordinateClosure (hc i) hq
  have hz : ζ i q ⬝ᵥ N.coeff i q *ᵥ ζ i q = 0 := by
    rcases mul_eq_zero.1 hgq with h | h
    · exact absurd h hρq.ne'
    · exact h
  have hζ : ζ i q = 0 := by
    by_contra hne
    have := (N.posDef i q hq').dotProduct_mulVec_pos hne
    simp only [star_trivial] at this
    exact this.ne' hz
  exact sub_eq_zero.1 hζ

/-! ### Holomorphy of `h + i l` -/

omit [Fintype ι] [CompactSpace M] in
/-- **Holomorphy from `dl = ⋆dh`.** If, in a surface chart `i` containing the
interior point `x`, the covector of `l` is the Hodge star (for the normalized
density of `C`) of the covector of `h`, then `h + i l` is holomorphic at `x`
on the Riemann surface of the conformal interior. -/
theorem mdifferentiableAt_of_chartHodgeStar (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (hA : OrientedSurfaceCover c) {h l : M → ℝ}
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l)
    (x : ConformalInterior hA (C.toInteriorConformalDensity hC hA.mem_atlas hA.orient))
    {i : ι} (hi : x.val ∈ (c i).source)
    (hstar : surfaceChartCovector l (c i) ((c i).coordinates x.val) =
      chartHodgeStar (normalizedDensity (C.coeff i ((c i).coordinates x.val)))
        (surfaceChartCovector h (c i) ((c i).coordinates x.val))) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun y : ConformalInterior hA (C.toInteriorConformalDensity hC hA.mem_atlas hA.orient) =>
        (h y.val : ℂ) + (l y.val : ℂ) * Complex.I) x := by
  have hc := hA.mem_atlas
  let F : M → ℂ := fun y => (h y : ℂ) + (l y : ℂ) * Complex.I
  change MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y => F y.val) x
  rw [ConformalInterior.mdifferentiableAt_iff_surfaceChart F x hi]
  set q := (c i).coordinates x.val with hqdef
  have hq : q ∈ (c i).domain := by
    change q ∈ ((c i).domain : Set ChartPlane)
    rw [← (c i).coordinates_image_source_interior (hc i)]
    exact ⟨x.val, ⟨hi, x.val_mem_interior⟩, rfl⟩
  have hq' := (c i).domain_subset_coordinateClosure (hc i) hq
  have hH := differentiableAt_coordinateReading c hc hh hq
  have hL := differentiableAt_coordinateReading c hc hl hq
  let G : ℂ → ℂ := fun w => F ((c i).coordinates.symm (chartComplexIso.symm w))
  have hsymm : chartComplexIso.symm (chartComplexIso q) = q :=
    chartComplexIso.symm_apply_apply q
  have hiso : DifferentiableAt ℝ (fun w : ℂ => chartComplexIso.symm w) (chartComplexIso q) :=
    chartComplexIso.symm.toContinuousLinearEquiv.differentiableAt
  have hH' : DifferentiableAt ℝ (fun w => (h ∘ (c i).coordinates.symm) (chartComplexIso.symm w))
      (chartComplexIso q) := by
    rw [← hsymm] at hH
    exact hH.comp _ hiso
  have hL' : DifferentiableAt ℝ (fun w => (l ∘ (c i).coordinates.symm) (chartComplexIso.symm w))
      (chartComplexIso q) := by
    rw [← hsymm] at hL
    exact hL.comp _ hiso
  have hGd : DifferentiableAt ℝ G (chartComplexIso q) := by
    have := (Complex.ofRealCLM.differentiableAt.comp _ hH').add
      ((Complex.ofRealCLM.differentiableAt.comp _ hL').mul_const Complex.I)
    exact this
  refine ⟨hGd, ?_⟩
  have hpos := (C.splitting i hq').2.2
  have hs := mat_symm_of_posDef hpos.1
  have hre : (fun z => (G (chartComplexIso z)).re) = h ∘ (c i).coordinates.symm := by
    funext z
    simp [G, F]
  have him : (fun z => (G (chartComplexIso z)).im) = l ∘ (c i).coordinates.symm := by
    funext z
    simp [G, F]
  have hrow0 := planarClassicalCovector_re_chartComplex hGd
  have hrow1 := planarClassicalCovector_im_chartComplex hGd
  rw [hre] at hrow0
  rw [him] at hrow1
  have hcov (f : M → ℝ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) :
      planarClassicalCovector (f ∘ (c i).coordinates.symm) q = surfaceChartCovector f (c i) q := by
    funext j
    rw [surfaceChartCovector_eq_fderiv c hc hf hq]
    simp [planarClassicalCovector, EuclideanSpace.basisFun_apply]
  rw [hcov h hh] at hrow0
  rw [hcov l hl] at hrow1
  refine rotation_commute_of_hodgeStar (N := normalizedDensity (C.coeff i q)) hs hpos.2 ?_
  change complexRealJacobian (fderiv ℝ G (chartComplexIso q)) 1 =
    chartHodgeStar _ (complexRealJacobian (fderiv ℝ G (chartComplexIso q)) 0)
  rw [← hrow0, ← hrow1, hstar]

include hc horient in
/-- **Lemma 9, energy conclusion.** Let `C` be a smooth conductivity density
with normalized density `N`, and let `h, l` be smooth and `N`-harmonic, with
`(N∇h)₀ = ∂₁l` and `(N∇l)₀ = -∂₁h` on every flat chart face (the chart form
of `(⋆dh)|∂ = dl|∂`, `(⋆dl)|∂ = -dh|∂`). Then `h + i l` is holomorphic on the
conformal interior. -/
theorem holomorphicTrace_mdifferentiable (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (hA : OrientedSurfaceCover c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {h l : M → ℝ} (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l)
    (hdivh : ∀ k, ∀ q ∈ (c k).domain, chartDivergence
      (fun x => normalizedDensity (C.coeff k x) *ᵥ surfaceChartCovector h (c k) x) q = 0)
    (hdivl : ∀ k, ∀ q ∈ (c k).domain, chartDivergence
      (fun x => normalizedDensity (C.coeff k x) *ᵥ surfaceChartCovector l (c k) x) q = 0)
    (hbh : ∀ k (y : ℝ), chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius →
      (normalizedDensity (C.coeff k (chartProductCoordinates.symm (0, y))) *ᵥ
        surfaceChartCovector h (c k) (chartProductCoordinates.symm (0, y))) 0 =
        surfaceChartCovector l (c k) (chartProductCoordinates.symm (0, y)) 1)
    (hbl : ∀ k (y : ℝ), chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius →
      (normalizedDensity (C.coeff k (chartProductCoordinates.symm (0, y))) *ᵥ
        surfaceChartCovector l (c k) (chartProductCoordinates.symm (0, y))) 0 =
        -surfaceChartCovector h (c k) (chartProductCoordinates.symm (0, y)) 1)
    (x : ConformalInterior hA (C.toInteriorConformalDensity hC hA.mem_atlas hA.orient)) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun y : ConformalInterior hA (C.toInteriorConformalDensity hC hA.mem_atlas hA.orient) =>
        (h y.val : ℂ) + (l y.val : ℂ) * Complex.I) x := by
  let N := C.normalized hC hc horient
  have hE := holomorphicTrace_energy hc horient N (C.normalized_isSmooth hc horient hC)
    (C.normalized_det hc horient hC) ρ hρ hh hl hdivh hdivl hbh hbl
  have h0 : surfaceHodgeDefect N ρ h l = 0 := hE.2.2.2
  obtain ⟨i, hi⟩ : ∃ i, 0 < ρ i x.val := by
    by_contra hne
    push Not at hne
    have hsum : (∑ j, ρ j x.val) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x.val)
    have : (∑ j, ρ j x.val) ≤ 0 := Finset.sum_nonpos fun j _ => hne j
    linarith
  have hsrc : x.val ∈ (c i).source := hρ i (subset_tsupport _ hi.ne')
  have hxs : x.val ∈ (c i).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hsrc
  have hq : (c i).coordinates x.val ∈ (c i).domain := by
    change (c i).coordinates x.val ∈ ((c i).domain : Set ChartPlane)
    rw [← (c i).coordinates_image_source_interior (hc i)]
    exact ⟨x.val, ⟨hsrc, x.val_mem_interior⟩, rfl⟩
  have hρq : 0 < ρ i ((c i).coordinates.symm ((c i).coordinates x.val)) := by
    rwa [(c i).coordinates.left_inv hxs]
  exact mdifferentiableAt_of_chartHodgeStar C hC hA hh hl x hsrc
    (chartHodgeStar_eq_of_surfaceHodgeDefect_eq_zero hc N ρ hh hl h0 i hq hρq)

end PLaplaceGenus

#print axioms PLaplaceGenus.covectorWedge_chartHodgeStar
#print axioms PLaplaceGenus.chartHodgeStar_chartHodgeStar
#print axioms PLaplaceGenus.hodgeDefect_pointwise
#print axioms PLaplaceGenus.rotation_commute_of_hodgeStar
#print axioms PLaplaceGenus.SurfaceConductivityDensity.normalized
#print axioms PLaplaceGenus.surfaceHodgeDefect_eq
#print axioms PLaplaceGenus.holomorphicTrace_energy
#print axioms PLaplaceGenus.chartHodgeStar_eq_of_surfaceHodgeDefect_eq_zero
#print axioms PLaplaceGenus.mdifferentiableAt_of_chartHodgeStar
#print axioms PLaplaceGenus.holomorphicTrace_mdifferentiable
