import HolomorphicTraceLinkedSegment

/-!
# Lemma 9, linked assembly: the chart comparison in the surface-2 strip chart

* `norm_clm_le_two_mul_covector`, `norm_fderivWithin_le_two_mul_covector` : the operator norm of a
  chart derivative is at most twice the (sup) norm of its covector.
* `norm_fderiv_le_of_complexReading` : if `V = u + i w` within `K` near `q`, then
  `‖DV(q)‖ ≤ ‖D_K u(q)‖ + ‖D_K w(q)‖`.
* `exists_strip_reading_comparison` : for a `C¹` homeomorphism `e` with `C¹` inverse and readings
  `v ε t ∘ e ∘ chartComplexIso = u₂ ε t + i w₂ ε t` on the closed chart core near a compact set of
  strip points, `sR ‖D v ε t‖ ≤ Cg (‖du₂ ε t‖ + ‖dw₂ ε t‖)` there, uniformly in `ε, t` (chain rule
  through `(e ∘ chartComplexIso)⁻¹` and compactness).
* `exists_thin_strip_mem_coordinateClosure` : a thin strip rectangle over a face segment lies in
  the closed chart core.
* `SecondSurfaceAnalyticData.thin` : analytic data on a thinner rectangle.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

local notation "E" => ChartPlane

theorem norm_clm_le_two_mul_covector (D : E →L[ℝ] ℝ) :
    ‖D‖ ≤ 2 * ‖(fun l => D (EuclideanSpace.single l 1) : Fin 2 → ℝ)‖ := by
  set ξ : Fin 2 → ℝ := fun l => D (EuclideanSpace.single l 1)
  refine D.opNorm_le_bound (by positivity) fun h => ?_
  have hh : h = (h 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (h 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have h0 : |h 0| ≤ ‖h‖ := SurfaceInwardCollar.abs_coord_le h 0
  have h1 : |h 1| ≤ ‖h‖ := SurfaceInwardCollar.abs_coord_le h 1
  have e0 : |ξ 0| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm ξ 0
  have e1 : |ξ 1| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm ξ 1
  have hD : D h = h 0 * ξ 0 + h 1 * ξ 1 := by
    conv_lhs => rw [hh]
    simp [ξ, map_add, map_smul, smul_eq_mul]
  rw [hD, Real.norm_eq_abs]
  calc |h 0 * ξ 0 + h 1 * ξ 1| ≤ |h 0| * |ξ 0| + |h 1| * |ξ 1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖h‖ * ‖ξ‖ + ‖h‖ * ‖ξ‖ := by gcongr
    _ = 2 * ‖ξ‖ * ‖h‖ := by ring

theorem norm_fderiv_le_of_complexReading {K : Set E} {q : E} (hK : UniqueDiffWithinAt ℝ K q)
    {u w : E → ℝ} (hu : DifferentiableWithinAt ℝ u K q) (hw : DifferentiableWithinAt ℝ w K q)
    {V : E → ℂ} (hV : DifferentiableAt ℝ V q) (hq : q ∈ K)
    (heq : ∀ᶠ y in 𝓝[K] q, V y = (u y : ℂ) + I * (w y : ℂ)) :
    ‖fderiv ℝ V q‖ ≤ ‖fderivWithin ℝ u K q‖ + ‖fderivWithin ℝ w K q‖ := by
  have hU : HasFDerivWithinAt (fun y => (u y : ℂ) + I * (w y : ℂ))
      (ofRealCLM.comp (fderivWithin ℝ u K q) + I • ofRealCLM.comp (fderivWithin ℝ w K q)) K q :=
    (ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt q hu.hasFDerivWithinAt).add
      ((ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt q hw.hasFDerivWithinAt).const_mul I)
  have hV' : HasFDerivWithinAt V _ K q :=
    hU.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hq)
  rw [hK.eq hV.hasFDerivAt.hasFDerivWithinAt hV']
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simp)
  · rw [norm_smul, Complex.norm_I, one_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simp)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

include hc in
theorem norm_fderivWithin_le_two_mul_covector {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (k : ι) {q : E} (hq : q ∈ (c k).coordinateClosure) :
    ‖fderivWithin ℝ (f ∘ (c k).coordinates.symm) (c k).coordinateClosure q‖ ≤
      2 * ‖surfaceChartCovector f (c k) q‖ := by
  rw [surfaceChartCovector_eq_fderivWithin hc hf k hq]
  exact norm_clm_le_two_mul_covector _

include hc in
theorem exists_strip_reading_comparison (k : ι) {e : ℂ ≃ₜ ℂ} (he : ContDiff ℝ 1 e)
    (hes : ContDiff ℝ 1 e.symm) {R : Set (ℝ × ℝ)} (hR : IsCompact R)
    (hRK : ∀ p ∈ R, stripToFace p ∈ (c k).coordinateClosure)
    {V : Set ℂ} (hV : IsOpen V) (hRV : ∀ p ∈ R, e (chartComplexIso (stripToFace p)) ∈ V)
    {sR : ℂ → ℝ} (hsR : ContinuousOn sR V) {v : ℝ → ℝ → ℂ → ℂ}
    (hv : ∀ ε t, DifferentiableOn ℝ (v ε t) V) {u₂ w₂ : ℝ → ℝ → M → ℝ}
    (hu₂ : ∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (u₂ ε t))
    (hw₂ : ∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₂ ε t))
    (hread : ∀ ε t, ∀ p ∈ R, ∀ᶠ y in 𝓝[(c k).coordinateClosure] stripToFace p,
      v ε t (e (chartComplexIso y)) =
        (u₂ ε t ((c k).coordinates.symm y) : ℂ) + I * (w₂ ε t ((c k).coordinates.symm y) : ℂ)) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ p ∈ R, ∀ ε t,
      sR (e (chartComplexIso (stripToFace p))) *
          ‖fderiv ℝ (v ε t) (e (chartComplexIso (stripToFace p)))‖ ≤
        Cg * (‖surfaceChartCovector (u₂ ε t) (c k) (stripToFace p)‖ +
          ‖surfaceChartCovector (w₂ ε t) (c k) (stripToFace p)‖) := by
  set Z : ℝ × ℝ → ℂ := fun p => e (chartComplexIso (stripToFace p)) with hZdef
  have hZc : Continuous Z :=
    e.continuous.comp (chartComplexIso.continuous.comp stripCLM.continuous)
  have hT : IsCompact (Z '' R) := hR.image hZc
  have hTV : Z '' R ⊆ V := by rintro _ ⟨p, hp, rfl⟩; exact hRV p hp
  obtain ⟨S, hS⟩ := hT.exists_bound_of_continuousOn (hsR.mono hTV)
  set Ψ : ℂ → E := fun z => chartComplexIso.symm (e.symm z) with hΨdef
  have hΨ : ContDiff ℝ 1 Ψ := chartComplexIso.symm.contDiff.comp hes
  obtain ⟨P, hP⟩ := hT.exists_bound_of_continuousOn
    (hΨ.continuous_fderiv one_ne_zero).continuousOn
  set S' := max S 0
  set P' := max P 0
  refine ⟨S' * (2 * P'), by positivity, fun p hp ε t => ?_⟩
  set q := stripToFace p
  set z := e (chartComplexIso q)
  have hq := hRK p hp
  have hzT : z ∈ Z '' R := ⟨p, hp, rfl⟩
  have hΨz : Ψ z = q := by simp [Ψ, z]
  have hvΨ : v ε t = (fun y => v ε t (e (chartComplexIso y))) ∘ Ψ := by
    funext w; simp [Ψ]
  have hΦd : DifferentiableAt ℝ (fun y => e (chartComplexIso y)) q :=
    (he.differentiable one_ne_zero (chartComplexIso q)).comp q
      chartComplexIso.toContinuousLinearEquiv.differentiableAt
  have hVd : DifferentiableAt ℝ (fun y => v ε t (e (chartComplexIso y))) q :=
    ((hv ε t).differentiableAt (hV.mem_nhds (hRV p hp))).comp q hΦd
  have hVd' : DifferentiableAt ℝ (fun y => v ε t (e (chartComplexIso y))) (Ψ z) := by
    rw [hΨz]; exact hVd
  have hchain : fderiv ℝ (v ε t) z =
      (fderiv ℝ (fun y => v ε t (e (chartComplexIso y))) q).comp (fderiv ℝ Ψ z) := by
    have h := (hVd'.hasFDerivAt.comp z (hΨ.differentiable one_ne_zero z).hasFDerivAt).fderiv
    rw [← hvΨ, hΨz] at h
    exact h
  have hK := uniqueDiffOn_coordinateClosure hc k q hq
  have hdu : DifferentiableWithinAt ℝ (u₂ ε t ∘ (c k).coordinates.symm)
      (c k).coordinateClosure q :=
    ((DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc (hu₂ ε t) k).differentiableOn
      (by simp)) q hq
  have hdw : DifferentiableWithinAt ℝ (w₂ ε t ∘ (c k).coordinates.symm)
      (c k).coordinateClosure q :=
    ((DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc (hw₂ ε t) k).differentiableOn
      (by simp)) q hq
  have hB := norm_fderiv_le_of_complexReading hK hdu hdw hVd hq (hread ε t p hp)
  have hBu := norm_fderivWithin_le_two_mul_covector hc (hu₂ ε t) k hq
  have hBw := norm_fderivWithin_le_two_mul_covector hc (hw₂ ε t) k hq
  have hSz : sR z ≤ S' := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hS z hzT).trans
    (le_max_left _ _))
  have hPz : ‖fderiv ℝ Ψ z‖ ≤ P' := (hP z hzT).trans (le_max_left _ _)
  have hDv : ‖fderiv ℝ (v ε t) z‖ ≤
      (2 * ‖surfaceChartCovector (u₂ ε t) (c k) q‖ +
        2 * ‖surfaceChartCovector (w₂ ε t) (c k) q‖) * P' := by
    rw [hchain]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul ((hB.trans (add_le_add hBu hBw))) hPz (norm_nonneg _) (by positivity)
  calc sR z * ‖fderiv ℝ (v ε t) z‖ ≤ S' * ‖fderiv ℝ (v ε t) z‖ :=
        mul_le_mul_of_nonneg_right hSz (norm_nonneg _)
    _ ≤ S' * ((2 * ‖surfaceChartCovector (u₂ ε t) (c k) q‖ +
        2 * ‖surfaceChartCovector (w₂ ε t) (c k) q‖) * P') :=
        mul_le_mul_of_nonneg_left hDv (le_max_right _ _)
    _ = S' * (2 * P') * (‖surfaceChartCovector (u₂ ε t) (c k) q‖ +
        ‖surfaceChartCovector (w₂ ε t) (c k) q‖) := by ring

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- **A thin strip rectangle in the closed chart core.** Over a face segment in the strip window,
the rectangle `Icc a b ×ˢ Icc 0 η` maps into the closed chart core for some `η > 0`. -/
theorem exists_thin_strip_mem_coordinateClosure (k : ι) {a b : ℝ}
    (hwin : Icc a b ⊆ stripWindow (c k)) :
    ∃ η > 0, ∀ p ∈ Icc a b ×ˢ Icc 0 η, stripToFace p ∈ (c k).coordinateClosure := by
  set O : Set (ℝ × ℝ) := stripToFace ⁻¹' ball (c k).center.val (c k).radius with hOdef
  have hO : IsOpen O := isOpen_ball.preimage stripCLM.continuous
  have hface : Icc a b ×ˢ ({0} : Set ℝ) ⊆ O := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy0 : y = 0 := hy
    subst hy0
    exact hwin hx
  obtain ⟨u, w, -, hw, hsu, h0w, huw⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    hO hface
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.1 hw 0 (h0w rfl)
  refine ⟨ε₁ / 2, half_pos hε₁, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hpO : (x, y) ∈ O := by
    refine huw ⟨hsu hx, hball ?_⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact mem_coordinateClosure_of_mem_ball (c := c) k hpO (by simpa using hy.1)

/-- The analytic data on a thinner strip rectangle. -/
def SecondSurfaceAnalyticData.thin {d : RelativelyCompactSurfaceChart M} {N : E → Mat₂}
    {g : M → ℝ} {a b : ℝ} {Φ₂ : E → ℂ} {γ₂ : ℝ → ℂ} {s₂ : ℝ → ℝ} {u₂ w₂ : ℝ → ℝ → M → ℝ}
    (A : SecondSurfaceAnalyticData d N g a b Φ₂ γ₂ s₂ u₂ w₂) (η : ℝ) (hη : 0 < η)
    (hle : η ≤ A.η₀) : SecondSurfaceAnalyticData d N g a b Φ₂ γ₂ s₂ u₂ w₂ :=
  have hR : Icc a b ×ˢ Icc 0 η ⊆ Icc a b ×ˢ Icc 0 A.η₀ := fun _ hp =>
    ⟨hp.1, hp.2.1, hp.2.2.trans hle⟩
  { A with
    η₀ := η
    hη₀ := hη
    hRV := fun p hp => A.hRV p (hR hp)
    hHz := fun p hp => A.hHz p (hR hp)
    hvread := fun ε t p hp => A.hvread ε t p (hR hp)
    hs0 := fun p hp => A.hs0 p (hR hp)
    hdiv := fun ε t p hp => A.hdiv ε t p (hR hp) }

end PLaplaceGenus

#print axioms PLaplaceGenus.norm_clm_le_two_mul_covector
#print axioms PLaplaceGenus.norm_fderiv_le_of_complexReading
#print axioms PLaplaceGenus.norm_fderivWithin_le_two_mul_covector
#print axioms PLaplaceGenus.exists_strip_reading_comparison
#print axioms PLaplaceGenus.exists_thin_strip_mem_coordinateClosure
#print axioms PLaplaceGenus.SecondSurfaceAnalyticData.thin
