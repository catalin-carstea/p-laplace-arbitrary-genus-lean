import SurfaceHalfPlaneLocalizedLimit
import SurfaceLinearBoundaryResponse
import BoundaryHalfPlanePositiveProfile

open Filter Set MeasureTheory TopologicalSpace Matrix TauCeti Metric
open scoped Manifold ContDiff ENNReal ComplexConjugate Topology

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private theorem one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a two_ne_top
local notation "X" => BoundaryTraceSpace (p := 2) c hc
local notation "T" => surfaceBoundaryTraceL c hc horient (p := (2 : ℝ≥0∞)) one_lt_two two_ne_top

include hc horient in
set_option maxHeartbeats 1800000 in
theorem hasSurfaceRectangleTrace_iff_eq (j : ι) (φ : ℝ → ℝ) (w : V)
    (hw : HasSurfaceRectangleTrace hc horient j φ w) (v : V) :
    HasSurfaceRectangleTrace hc horient j φ v ↔ T v = T w := by
  constructor
  · intro hv
    apply boundaryTraceCoordinatesL_injective (p := 2) c hc
    funext i
    apply Lp.ext
    exact (hv i).trans (hw i).symm
  · intro he i
    rw [he]
    exact hw i

include hc horient in
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The local rectangle infimum computes the genuine weak boundary
quadratic response at the corresponding full fractional trace. -/
theorem surfaceDensityRectangleInf_eq_response
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (H : X →L[ℝ] V) (Λ : X →L[ℝ] X →L[ℝ] ℝ)
    (hH : ∀ f, T (H f) = f)
    (hΛ : ∀ f (w : V), Λ f (T w) = surfaceDensityFlux hc horient C ρ (H f).val w.val)
    (j : ι) (φ : ℝ → ℝ) (w : V) (hw : HasSurfaceRectangleTrace hc horient j φ w) :
    surfaceDensityRectangleInf hc horient C ρ j φ = Λ (T w) (T w) := by
  let f := T w
  let F (u v : V) := surfaceDensityFlux hc horient C ρ u.val v.val
  let S := {e | ∃ v : V, HasSurfaceRectangleTrace hc horient j φ v ∧ e = F v v}
  have hmem : F (H f) (H f) ∈ S :=
    ⟨H f, (hasSurfaceRectangleTrace_iff_eq hc horient j φ w hw (H f)).2 (hH f), rfl⟩
  obtain ⟨σ, hσC, hσP, hσcoord⟩ := exists_surfaceDensityWeight hc horient C ρ hρ
  obtain ⟨B, hB⟩ := exists_surfaceDensityBilinear hc horient C g hσC hσP hσcoord ρ hρ
  have hnn (z : V) : 0 ≤ F z z := by
    unfold F surfaceDensityFlux
    apply Finset.sum_nonneg
    intro i _
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane))
      (c i).domain.isOpen.measurableSet] with q hq
    exact mul_nonneg (ρ.nonneg i _) ((C.posDef i q
      ((c i).domain_subset_coordinateClosure (hc i) hq)).posSemidef.dotProduct_mulVec_nonneg _)
  have hlo (e : ℝ) (he : e ∈ S) : F (H f) (H f) ≤ e := by
    obtain ⟨v, hv, rfl⟩ := he
    let z := v - H f
    have hv' : T v = f := (hasSurfaceRectangleTrace_iff_eq hc horient j φ w hw v).1 hv
    have hz : T z = 0 := by
      change T (v - H f) = 0
      calc
        _ = T v - T (H f) := map_sub (T) v (H f)
        _ = 0 := by rw [hH, hv', sub_self]
    have h0 : F (H f) z = 0 := by
      change surfaceDensityFlux hc horient C ρ (H f).val z.val = 0
      rw [← hΛ, hz, map_zero]
    have h0' : F z (H f) = 0 :=
      (surfaceDensityFlux_symm hc horient C ρ z.val (H f).val).trans h0
    have hvH : v = H f + z := by simp [z]
    have hbadd (u x y : V) : F (u + x) y = F u y + F x y := by
      simp only [F, ← hB, Submodule.coe_add, map_add, add_apply]
    have hbadd' (u x y : V) : F u (x + y) = F u x + F u y := by
      simp only [F, ← hB, Submodule.coe_add, map_add]
    rw [hvH, hbadd, hbadd', hbadd', h0, h0']
    linarith [hnn z]
  have hmin : sInf S = F (H f) (H f) :=
    le_antisymm (csInf_le ⟨_, hlo⟩ hmem) (le_csInf ⟨_, hmem⟩ hlo)
  change sInf S = Λ f f
  rw [hmin]
  change surfaceDensityFlux hc horient C ρ (H f).val (H f).val = Λ f f
  rw [← hΛ, hH]

/-- Equality of the weak quadratic DN responses gives equality of the
determinants at every common boundary chart point, once a single real
compact Schwartz profile has strictly positive symbol norm. -/
theorem surfaceDensity_boundary_det_eq_of_response
    (C₀ C₁ : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (H₀ H₁ : X →L[ℝ] V) (Λ : X →L[ℝ] X →L[ℝ] ℝ)
    (hH₀ : ∀ f, T (H₀ f) = f) (hH₁ : ∀ f, T (H₁ f) = f)
    (hΛ₀ : ∀ f (w : V), Λ f (T w) = surfaceDensityFlux hc horient C₀ ρ (H₀ f).val w.val)
    (hΛ₁ : ∀ f (w : V), Λ f (T w) = surfaceDensityFlux hc horient C₁ ρ (H₁ f).val w.val)
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (hface : r.face ⊆ (c j).innerBoundaryWindow)
    {y₀ : ℝ} (hy₀ : y₀ ∈ r.face)
    (η : SchwartzMap ℝ ℂ) (hηr : ∀ y, conj (η y) = η y) (R₀ : ℝ)
    (hη : ∀ y, R₀ ≤ |y| → η y = 0)
    (hηE : 0 < ∫ ξ, |ξ| * ‖angularSchwartzFourier η ξ‖ ^ (2 : ℕ)) :
    (C₀.coeff j (chartProductCoordinates.symm (0, y₀))).det =
      (C₁.coeff j (chartProductCoordinates.symm (0, y₀))).det := by
  let q₀ := chartProductCoordinates.symm (0, y₀)
  let A₀ := C₀.coeff j q₀
  let A₁ := C₁.coeff j q₀
  let F := fun (ε : ℝ) (y : ℝ) => (η (ε⁻¹ * (y - y₀))).re
  let L := ∫ ξ, |ξ| * ‖angularSchwartzFourier η ξ‖ ^ (2 : ℕ)
  have h₀ := tendsto_surfaceDensityRectangleInf_dilation hc horient C₀ g ρ hρ j r hface hy₀ η hηr R₀ hη
  have h₁ := tendsto_surfaceDensityRectangleInf_dilation hc horient C₁ g ρ hρ j r hface hy₀ η hηr R₀ hη
  let R := max 1 (R₀ + 1)
  have hRp : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hRη (y : ℝ) (hy : R < |y|) : η y = 0 :=
    hη y ((show R₀ ≤ R from (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)).trans hy.le)
  have hA₀ : A₀.PosDef := C₀.posDef j q₀ (boundaryModelPoint_mem_coordinateClosure (c j) (hface hy₀))
  let γ := angularSchwartzFourier η
  let φ₀ := halfPlaneRealPrimalTrial (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) γ R
  have hc₀ : 0 < A₀ 0 0 := hA₀.diag_pos
  have hφ₀ : ContDiff ℝ 1 φ₀ := (halfPlaneRealPrimalTrial_contDiff_gradient hc₀ γ.integrable
    (schwartz_moment_tangent γ) (@schwartz_moment_inward (A₀ 1 1) (A₀ 1 0) (A₀ 0 0) hc₀ γ) R).1
  have hφK : HasCompactSupport φ₀ := halfPlaneRealPrimalTrial_hasCompactSupport hRp _ _ _ _
  have hz : (0, y₀) ∈ r.ambient := ⟨⟨neg_lt_zero.mpr r.R_pos, r.R_pos⟩, hy₀⟩
  have hsame : ∀ᶠ ε : ℝ in 𝓝[Ioi 0] 0,
      surfaceDensityRectangleInf hc horient C₀ ρ j (F ε) =
        surfaceDensityRectangleInf hc horient C₁ ρ j (F ε) := by
    filter_upwards [eventually_exists_surfaceHalfPlanePrimalTrial hc horient C₀ g ρ hρ j r hface
      hy₀ η hRp hRη, eventually_boundaryModel_support_subset hφK (isOpen_Ioo.prod isOpen_Ioo) hz]
      with ε hε hSε
    obtain ⟨w, hw, _, _⟩ := hε
    let φ := φ₀ ∘ boundaryModelPullback ε y₀
    have hf (y : ℝ) : φ (0, y) = F ε y := by
      have hq : boundaryModelPullback ε y₀ (0, y) = (0, ε⁻¹ * (y - y₀)) := by
        ext <;> simp [boundaryModelPullback]
      change φ₀ (boundaryModelPullback ε y₀ (0, y)) = _
      rw [hq]
      exact halfPlaneRealPrimalTrial_hasTrace hRp _ _ _ η hRη _
    have hwf : HasSurfaceRectangleTrace hc horient j (F ε) w :=
      surfaceRectangleTrial_global_trace hc horient j r φ
        (hφ₀.comp (contDiff_boundaryModelPullback ε y₀)) hSε (F ε) hf w hw
    rw [surfaceDensityRectangleInf_eq_response hc horient C₀ g ρ hρ H₀ Λ hH₀ hΛ₀ j (F ε) w hwf,
      surfaceDensityRectangleInf_eq_response hc horient C₁ g ρ hρ H₁ Λ hH₁ hΛ₁ j (F ε) w hwf]
  have hne : NeBot (𝓝[Ioi (0 : ℝ)] (0 : ℝ)) := by
    exact mem_closure_iff_nhdsWithin_neBot.mp
      (by simpa only [closure_Ioi, mem_Ici] using (le_rfl : (0 : ℝ) ≤ 0))
  have hMul : Real.sqrt A₀.det * L = Real.sqrt A₁.det * L :=
    tendsto_nhds_unique (h₀.congr' hsame) h₁
  have hs : Real.sqrt A₀.det = Real.sqrt A₁.det := mul_right_cancel₀ hηE.ne' hMul
  have hA₁ : A₁.PosDef := C₁.posDef j q₀ (boundaryModelPoint_mem_coordinateClosure (c j) (hface hy₀))
  have h := congrArg (fun x : ℝ => x ^ 2) hs
  rwa [Real.sq_sqrt hA₀.det_pos.le, Real.sq_sqrt hA₁.det_pos.le] at h

/-- Positive continuous surface conductivities with identical weak linear
boundary response have identical chart determinants at the boundary. -/
theorem surfaceDensity_boundary_det_eq_of_weakDN
    (C₀ C₁ : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (H₀ H₁ : X →L[ℝ] V) (Λ : X →L[ℝ] X →L[ℝ] ℝ)
    (hH₀ : ∀ f, T (H₀ f) = f) (hH₁ : ∀ f, T (H₁ f) = f)
    (hΛ₀ : ∀ f (w : V), Λ f (T w) = surfaceDensityFlux hc horient C₀ ρ (H₀ f).val w.val)
    (hΛ₁ : ∀ f (w : V), Λ f (T w) = surfaceDensityFlux hc horient C₁ ρ (H₁ f).val w.val)
    (j : ι) {y₀ : ℝ} (hy₀ : y₀ ∈ (c j).innerBoundaryWindow) :
    (C₀.coeff j (chartProductCoordinates.symm (0, y₀))).det =
      (C₁.coeff j (chartProductCoordinates.symm (0, y₀))).det := by
  obtain ⟨η, hηr, hη, hηE⟩ := exists_real_positive_angularSchwartzProfile
  obtain ⟨r, hy, hface⟩ := SurfaceBoundaryRectangle.exists_face_mem_innerBoundaryWindow hy₀
  exact surfaceDensity_boundary_det_eq_of_response hc horient C₀ C₁ g ρ hρ H₀ H₁ Λ
    hH₀ hH₁ hΛ₀ hΛ₁ j r hface hy η hηr 2 hη hηE

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDensityRectangleInf_eq_response
#print axioms PLaplaceGenus.surfaceDensity_boundary_det_eq_of_response

#print axioms PLaplaceGenus.surfaceDensity_boundary_det_eq_of_weakDN
