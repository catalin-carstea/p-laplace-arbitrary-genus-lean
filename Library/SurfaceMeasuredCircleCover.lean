import SurfaceMeasuredCircleRectangle
import SurfaceCircleFaceNeighborhood
import SurfaceCircleFaceSpeedArc
import SurfaceCircleFixedMeasureArc

noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold ENNReal NNReal Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "I₁" => 𝓘(ℝ, E₁)
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((𝓡∂ 2).boundary M)

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype κ] [Nonempty (Bd M)]
    [MeasurableSpace (Bd M)] [BorelSpace (Bd M)]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local instance measuredCircleCoverBoundaryManifold : IsManifold I₁ ∞ (Bd M) := isManifold_boundary M
variable [IsManifold I₁ 1 (Bd M)]

local notation "atlasFam" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) atlasFam hpTop

include hp in
set_option maxHeartbeats 7900000 in
set_option synthInstance.maxHeartbeats 240000 in
set_option backward.isDefEq.respectTransparency false in
/-- The same chosen positive component circles, their fixed density,
and eligible positive preferred charts generate a finite family of
actual weak boundary-current rectangles. -/
theorem exists_measuredCurrentRectangleCover_of_circles
    (l : Manifold.OrientationLift HS M (Fin 2))
    (hl : l.modelOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)
    {eligible : Type*} (j₀ : eligible → ι)
    (base : eligible → Bd M) (hcPref : ∀ j, (c (j₀ j)).chart = chartAt H (base j).val)
    (hcCover : ∀ x : Bd M, ∃ i, x.val ∈ (c (j₀ i)).innerSource)
    (hcSign : ∀ j (x : Bd M), x.val ∈ (c (j₀ j)).innerSource →
      ∀ hx : x.val ∈ (chartAt H (base j).val).source, l.sign (base j).val ⟨x.val, hx⟩ = 1)
    (C : E₁ ≃L[ℝ] ℝ) (hC : ∀ x, C x = x 0)
    (e : κ → Circle → Bd M) (he : ∀ j, IsLocalDiffeomorph I₁ I₁ ∞ (e j))
    (heInj : ∀ j, Injective (e j)) (heDis : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (heCover : ∀ x, ∃ j z, e j z = x)
    (heOr : ∀ j z, Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.model (I := I₁) (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation (by simp))
      (Manifold.Orientation.mk l.boundary) (fun z₁ : E₁ => e j (Circle.exp ((2 * Real.pi) * C z₁))) z)
    (density : κ → Circle → ℝ≥0) (hdensity : ∀ j, Continuous (density j))
    (hdPos : ∀ j z, 0 < density j z)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (u : V)
    (v : ι → ChartPlane → Covector)
    (hv : ∀ j, ∀ᵐ q ∂(atlasFam).chartMeasure j, WithLp.ofLp (W1p.gradient (u.val j) q) = v j q)
    (hvC : ∀ j, ContinuousOn (v j) (c j).coordinateClosure) :
    let Q := fun i t => e i (Circle.exp ((2 * Real.pi) * t))
    ∃ (S : Finset (Bd M))
      (B : S → MeasuredCurrentRectangle hc ho hpTop g σ u (circleComponentMeasuredBoundary e density))
      (i : S → κ) (T : S → Set ℝ) (s : S → ℝ → ℝ),
      (univ : Set (Bd M)) ⊆ (⋃ a, (B a).window) ∧
      (∀ a, IsOpen (T a) ∧ Q (i a) '' (T a) = (B a).window) ∧
      (∀ a, ContinuousOn (s a) (T a)) ∧
      (∀ a t, t ∈ T a → 0 < s a t) ∧
      (∀ a t, t ∈ T a →
        let y := fun t' => (chartProductCoordinates ((c (B a).chart).coordinates
          (Q (i a) t').val)).2
        (Q (i a) t).val ∈ (c (B a).chart).innerSource ∧
        y t ∈ (c (B a).chart).innerBoundaryWindow ∧
        (c (B a).chart).coordinates (Q (i a) t).val = surfaceBoundaryLine (y t) ∧
        HasDerivAt y (-s a t) t ∧
          (B a).current (Q (i a) t) =
            -s a t * (surfaceChartFluxVector p.toReal g σ (B a).chart (v (B a).chart) (0, y t)).1 /
            (density (i a) (Circle.exp ((2 * Real.pi) * t)) : ℝ)) := by
  let Q := fun j t => e j (Circle.exp ((2 * Real.pi) * t))
  have hQ (i : κ) : IsLocalHomeomorph (Q i) := isLocalHomeomorph_standardCircleParameter (e i) (he i)
  have heCont (i : κ) := (he i).isLocalHomeomorph.continuous
  have hCvr (x : Bd M) : ∃ j t, Q j t = x := by
    obtain ⟨j,z,hz⟩ := heCover x
    obtain ⟨θ,hθ⟩ := Circle.exp_surjective z
    have hn : (2 * Real.pi) ≠ 0 := by positivity
    refine ⟨j, θ / (2 * Real.pi), ?_⟩
    dsimp [Q]
    rw [mul_div_cancel₀ _ hn, hθ]
    exact hz
  obtain ⟨S, j, m, r, A, b, b₀, hB, hCov⟩ :=
    exists_finite_surfaceCircleFaceCover (c ∘ j₀) (fun i => hc (j₀ i)) hcCover Q hQ hCvr
  let μ := circleComponentMeasuredBoundary e density
  let T := fun a : S => (b a).source ∩ Q (m a) ⁻¹' (A a).window
  have hR (a : S) :
      ∃ (B : MeasuredCurrentRectangle hc ho hpTop g σ u μ) (s : ℝ → ℝ),
        B.window = (A a).window ∧ IsOpen (T a) ∧ Q (m a) '' (T a) = B.window ∧
        ContinuousOn s (T a) ∧ (∀ t ∈ T a, 0 < s t) ∧
        (∀ t ∈ T a, let y := fun t' => (chartProductCoordinates ((c B.chart).coordinates
            (Q (m a) t').val)).2
          (Q (m a) t).val ∈ (c B.chart).innerSource ∧
          y t ∈ (c B.chart).innerBoundaryWindow ∧
          (c B.chart).coordinates (Q (m a) t).val = surfaceBoundaryLine (y t) ∧
          HasDerivAt y (-s t) t ∧ B.current (Q (m a) t) =
            -s t * (surfaceChartFluxVector p.toReal g σ B.chart (v B.chart) (0, y t)).1 /
            (density (m a) (Circle.exp ((2 * Real.pi) * t)) : ℝ)) := by
    let T' := T a
    have hMaps : MapsTo (Q (m a)) T' (A a).window := fun _ ht => ht.2
    obtain ⟨hEq, hAb, hPeriod⟩ := hB a
    have hT : IsOpen T' := (b a).open_source.inter ((A a).open_window.preimage (hQ _).continuous)
    have hImg : Q (m a) '' T' = (A a).window := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ht.2
      · intro hx
        have hs := (b a).map_target (hAb hx)
        have heq := (hEq hs).trans ((b a).right_inv (hAb hx))
        exact ⟨(b a).symm x, ⟨hs, by change Q (m a) ((b a).symm x) ∈ (A a).window; rwa [heq]⟩, heq⟩
    let Q₁ := fun z : E₁ => Q (m a) (C z)
    have hQ₁ : ContMDiff I₁ I₁ 2 Q₁ := by
      have hscale : ContMDiff I₁ 𝓘(ℝ) 2 (fun z : E₁ => (2 * Real.pi) * C z) :=
        (contDiff_const.mul C.contDiff).contMDiff
      exact ((he (m a)).contMDiff.of_le (by simp)).comp (contMDiff_circleExp.comp hscale)
    have hRead : Q₁ ∘ C.symm = Q (m a) := by
      funext t
      change Q (m a) (C (C.symm t)) = Q (m a) t
      rw [ContinuousLinearEquiv.apply_symm_apply]
    have hSign (t : ℝ) (ht : t ∈ T') (hx : (Q₁ (C.symm t)).val ∈ (chartAt H (base (j a)).val).source) :
        l.sign (base (j a)).val ⟨(Q₁ (C.symm t)).val, hx⟩ = 1 := by
      apply hcSign
      have h := hMaps ht
      rw [(A a).window_eq] at h
      simpa only [Q₁, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using h.1
    obtain ⟨s, hs, hsPos, hSpeed⟩ := exists_preferredBoundaryCircleSpeed
      l hl (base (j a)) (c (j₀ (j a))) (hcPref (j a)) (r a) (A a) C hC Q₁ hQ₁ hT
      (by rw [hRead]; exact hMaps) hSign (fun t _ => heOr (m a) (C.symm t))
    have hD (t : ℝ) (ht : t ∈ T') : HasDerivAt ((A a).coordinate ∘ Q (m a)) (-s t) t := by
      have h := hSpeed t ht
      rwa [hRead] at h
    let w := fun t : ℝ => density (m a) (Circle.exp ((2 * Real.pi) * t))
    have hμ : Measure.map (Q (m a)) ((volume.restrict T').withDensity (fun t => (w t : ℝ≥0∞))) =
        μ.restrict (A a).window := by
      symm
      apply circleComponentMeasuredBoundary_restrict_arc e heCont density hdensity
        (m a) (b₀ a) (A a).open_window.measurableSet
        (show T' ⊆ Ioc (b₀ a) (b₀ a + 1) from fun _ ht => hPeriod ht.1) Q (fun _ _ => rfl)
        (injOn_standardCircleParameter_period (e (m a)) (heInj (m a)) _) hImg
      intro i hi
      apply (heDis hi).mono_right
      intro x hx
      have hxi : x ∈ Q (m a) '' T' := hImg.symm ▸ hx
      obtain ⟨t,_,rfl⟩ := hxi
      exact ⟨_,rfl⟩
    have hw : Continuous w := (hdensity (m a)).comp
      (isLocalHomeomorph_circleExp.continuous.comp (continuous_const.mul continuous_id))
    obtain ⟨B, hBw, _, _, hBC, hBchart⟩ := exists_measuredCurrentRectangle_of_circleArc hc ho hp hpTop g σ hσ u
      (j₀ (j a)) (r a) (A a) (v (j₀ (j a))) (hv (j₀ (j a))) (hvC (j₀ (j a))) (Q (m a)) (hQ _).continuous
      (b a) hEq hAb s hs hsPos hD w hw.continuousOn (fun t _ => hdPos (m a) (Circle.exp ((2 * Real.pi) * t))) μ hμ
    refine ⟨B, s, hBw, hT, hImg.trans hBw.symm, hs, hsPos, ?_⟩
    intro t ht
    dsimp only
    rw [hBchart]
    let d := c (j₀ (j a))
    let x := Q (m a) t
    have hcoord : (A a).coordinate = fun q : Bd M =>
        (chartProductCoordinates (d.coordinates q.val)).2 := by
      simpa only [Function.comp_apply, d] using (A a).coordinate_eq
    have hyRead (u : ℝ) :
        (chartProductCoordinates ((c (j₀ (j a))).coordinates (Q (m a) u).val)).2 =
          (A a).coordinate (Q (m a) u) := (congrFun hcoord _).symm
    simp_rw [hyRead]
    change x.val ∈ d.innerSource ∧
      (A a).coordinate x ∈ d.innerBoundaryWindow ∧
      d.coordinates x.val = surfaceBoundaryLine ((A a).coordinate x) ∧
      HasDerivAt ((A a).coordinate ∘ Q (m a)) (-s t) t ∧
      B.current x =
        -s t * (surfaceChartFluxVector p.toReal g σ (j₀ (j a)) (v (j₀ (j a)))
          (0,(A a).coordinate x)).1 / (w t : ℝ)
    have hxA : x ∈ (A a).window := hMaps ht
    have hinner : x.val ∈ d.innerSource := by
      have h := hxA
      rw [(A a).window_eq] at h
      exact h.1
    let y := (A a).coordinate x
    have hy : y ∈ (r a).face := (A a).coordinate_maps hxA
    have hline : d.coordinates x.val = surfaceBoundaryLine y := by
      have h := (A a).chart_read y hy
      rw [(A a).read_coordinate hxA] at h
      apply chartProductCoordinates.injective
      refine h.trans ?_
      simp [chartProductCoordinates_apply]
    have hwin : y ∈ d.innerBoundaryWindow := by
      refine ⟨x.val, hinner, ?_⟩
      apply Subtype.ext
      exact hline
    exact ⟨hinner, hwin, hline, hD t ht, hBC t ht⟩
  choose B s hBw hTo hTimg hs hsp hRead using hR
  exact ⟨S, B, m, T, s, by simp only [hBw]; exact hCov,
    fun a => ⟨hTo a, hTimg a⟩, hs, hsp, hRead⟩

#print axioms exists_measuredCurrentRectangleCover_of_circles

end PLaplaceGenus
