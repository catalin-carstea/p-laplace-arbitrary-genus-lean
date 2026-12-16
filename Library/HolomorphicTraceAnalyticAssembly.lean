import HolomorphicTraceAnalyticGeometry

/-!
# Lemma 9, surface 2: discharge of `SecondSurfaceAnalyticPremise`

The analytic data of `SecondSurfaceAnalyticData` are constructed on a working open set `B` of
the chart plane around the face segment:

* `H = g + i g̃`, where `g̃` is the strip primitive of the pulled-back `⋆_N dg` (closed in the
  interior because `g` is `N`-harmonic), and `∂̄H = 0` on the closed rectangle follows from the
  isothermal Hodge-star relation;
* `sR = (det C₂)^{1/4}` and the readings `v` of `u₂ + i w₂`, read through `ψ = Φ₂⁻¹`; the weighted
  equation holds in the interior by the Liouville transform and on the face by continuity.
-/

noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex
open scoped Manifold ContDiff Topology Laplacian

namespace PLaplaceGenus

local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

include hc in
/-- The chart covector of a smooth function is smooth on the closed core. -/
theorem contDiffOn_surfaceChartCovector (k : ι) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (l : Fin 2) :
    ContDiffOn ℝ ∞ (fun q => surfaceChartCovector f (c k) q l) (c k).coordinateClosure := by
  have h := contDiffOn_pi.1 (DirichletHolder.contDiffOn_smoothChartCovector c hc hf k) l
  refine h.congr fun q hq => ?_
  rw [surfaceChartCovector_eq_fderivWithin hc hf k hq]
  simp [DirichletHolder.smoothChartCovector, EuclideanSpace.basisFun_apply]

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- Smoothness of `det C` on the closed core. -/
theorem contDiffOn_coeff_det (C : SurfaceConductivityDensity c) (h : C.IsSmooth c) (k : ι) :
    ContDiffOn ℝ ∞ (fun q => (C.coeff k q).det) (c k).coordinateClosure := by
  simp only [Matrix.det_fin_two]
  exact ((h k 0 0).mul (h k 1 1)).sub ((h k 0 1).mul (h k 1 0))

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- Smoothness of `(det C)^{1/4}` on the closed core. -/
theorem contDiffOn_quarterDet (C : SurfaceConductivityDensity c) (h : C.IsSmooth c) (k : ι) :
    ContDiffOn ℝ ∞ (fun q => √(√(C.coeff k q).det)) (c k).coordinateClosure := by
  have hd := contDiffOn_coeff_det C h k
  have h1 : ContDiffOn ℝ ∞ (fun q => √(C.coeff k q).det) (c k).coordinateClosure :=
    hd.sqrt fun q hq => (C.posDef k q hq).det_pos.ne'
  exact h1.sqrt fun q hq => (Real.sqrt_pos.2 (C.posDef k q hq).det_pos).ne'

include hc in
/-- Smoothness of the normalized flux components on the closed core. -/
theorem contDiffOn_normalizedFlux (C : SurfaceConductivityDensity c) (h : C.IsSmooth c) (k : ι)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun q => (normalizedDensity (C.coeff k q) *ᵥ surfaceChartCovector f (c k) q) i)
      (c k).coordinateClosure := by
  have hd := contDiffOn_coeff_det C h k
  have hinv : ContDiffOn ℝ ∞ (fun q => (√(C.coeff k q).det)⁻¹) (c k).coordinateClosure :=
    (hd.sqrt fun q hq => (C.posDef k q hq).det_pos.ne').inv
      fun q hq => (Real.sqrt_pos.2 (C.posDef k q hq).det_pos).ne'
  have hN : ∀ j, ContDiffOn ℝ ∞ (fun q => normalizedDensity (C.coeff k q) i j)
      (c k).coordinateClosure := fun j => by
    simp only [normalizedDensity, Matrix.smul_apply, smul_eq_mul]
    exact hinv.mul (h k i j)
  simp only [mulVec_two]
  exact ((hN 0).mul (contDiffOn_surfaceChartCovector hc k hf 0)).add
    ((hN 1).mul (contDiffOn_surfaceChartCovector hc k hf 1))

include hc in
/-- **The working neighbourhood of a face segment.** -/
theorem exists_analytic_workingSet (k : ι) {e : ℂ ≃ₜ ℂ} (he : ContDiff ℝ 1 e) {U : Set E}
    (hU : IsOpen U) {a b : ℝ} (hwin : Icc a b ⊆ stripWindow (c k))
    (hfU : ∀ x ∈ Icc a b, stripToFace (x, 0) ∈ U)
    (hdet0 : ∀ x ∈ Icc a b,
      (complexRealJacobian (fderiv ℝ e (chartComplexIso (stripToFace (x, 0))))).det ≠ 0) :
    ∃ S' : Set E, IsCompact S' ∧
      (∀ q ∈ S', q ∈ ball (c k).center.val (c k).radius ∧ q 0 = 0) ∧
      (∀ x ∈ Icc a b, stripToFace (x, 0) ∈ S') ∧
    ∃ B : Set E, IsOpen B ∧ B ⊆ U ∧ (∀ q ∈ B, q ∈ ball (c k).center.val (c k).radius) ∧
      (∀ q ∈ B, (complexRealJacobian (fderiv ℝ e (chartComplexIso q))).det ≠ 0) ∧
      (∀ q ∈ B, 0 < q 0 → q ∈ (c k).domain) ∧
      (∀ q ∈ B, 0 ≤ q 0 → ∃ s ∈ S', dist q s ≤ q 0) ∧
      ∀ δ > 0, ∃ η₀ > 0, η₀ < δ ∧ ∀ p ∈ Icc a b ×ˢ Icc 0 η₀, stripToFace p ∈ B := by
  set face : ℝ → E := fun x => stripToFace (x, 0) with hface
  have hfc : Continuous face := contDiff_stripToFace_face.continuous
  set U' : Set E := U ∩ {q | (complexRealJacobian (fderiv ℝ e (chartComplexIso q))).det ≠ 0}
  have hU' : IsOpen U' :=
    hU.inter ((continuous_det_complexRealJacobian he).isOpen_preimage _ isOpen_compl_singleton)
  set W : Set ℝ := stripWindow (c k) ∩ face ⁻¹' U'
  have hW : IsOpen W := (isOpen_stripWindow (c k)).inter (hU'.preimage hfc)
  have hIW : Icc a b ⊆ W := fun x hx => ⟨hwin hx, hfU x hx, hdet0 x hx⟩
  obtain ⟨ε, hε, hεW⟩ := isCompact_Icc.exists_cthickening_subset_open hW hIW
  set J := cthickening ε (Icc a b)
  have hJ : IsCompact J := isCompact_Icc.cthickening
  refine ⟨face '' J, hJ.image hfc, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hεW hx).1, rfl⟩
  · intro x hx
    exact ⟨x, self_subset_cthickening _ hx, rfl⟩
  set B : Set E := {q | q ∈ U' ∧ q ∈ ball (c k).center.val (c k).radius ∧
    -q 1 ∈ thickening ε (Icc a b)}
  have hc1 : Continuous fun q : E => -q 1 :=
    ((EuclideanSpace.proj (1 : Fin 2) : E →L[ℝ] ℝ).continuous).neg
  have hB : IsOpen B :=
    hU'.inter (isOpen_ball.inter (isOpen_thickening.preimage hc1))
  refine ⟨B, hB, fun q hq => hq.1.1, fun q hq => hq.2.1, fun q hq => hq.1.2, fun q hq h0 => ⟨hq.2.1, h0⟩, ?_, ?_⟩
  · intro q hq h0
    refine ⟨face (-q 1), ⟨-q 1, thickening_subset_cthickening _ _ hq.2.2, rfl⟩, ?_⟩
    rw [hface]
    simp only
    rw [dist_face_of_coord, abs_of_nonneg h0]
  · intro δ hδ
    set S := face '' Icc a b
    have hS : IsCompact S := isCompact_Icc.image hfc
    have hSO : S ⊆ U' ∩ ball (c k).center.val (c k).radius := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨hfU x hx, hdet0 x hx⟩, hwin hx⟩
    obtain ⟨δ₁, hδ₁, hδ₁S⟩ := hS.exists_thickening_subset_open (hU'.inter isOpen_ball) hSO
    refine ⟨min (δ / 2) (δ₁ / 2), lt_min (half_pos hδ) (half_pos hδ₁),
      (min_le_left _ _).trans_lt (half_lt_self hδ), ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hmem : stripToFace (x, y) ∈ thickening δ₁ S := by
      refine mem_thickening_iff.2 ⟨face x, ⟨x, hx, rfl⟩, ?_⟩
      rw [hface]; simp only
      rw [dist_stripToFace_face, abs_of_nonneg hy.1]
      exact hy.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁))
    refine ⟨(hδ₁S hmem).1, (hδ₁S hmem).2, ?_⟩
    simp only [stripToFace_one, neg_neg]
    exact self_subset_thickening hε _ hx

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_surfaceChartCovector
#print axioms PLaplaceGenus.contDiffOn_quarterDet
#print axioms PLaplaceGenus.contDiffOn_normalizedFlux
#print axioms PLaplaceGenus.exists_analytic_workingSet
