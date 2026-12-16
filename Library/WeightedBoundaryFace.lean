import HolomorphicTraceSecondFace

/-!
# Lemma 9, boundary step: `|dv₂| ≤ Λ |dv₁|` at the face

Step 1 of the boundary estimate `sup_{∂M} e^{-εth} |s₂ dv₂| ≤ c t` of Lemma 9
(`inverse-uniqueness.tex`): at a face point of a boundary chart the chart covector of the
surface-2 solution `v₂` is a fixed linear image of that of `v₁`:

* the tangential components agree, since `v₂ = v₁` on `∂M` (`face_tangential_covector_eq`);
* the conormal currents agree, `(C₁ dv₁)₀ = (C₂ dv₂)₀` (`faceCurrent_eq_on_ball`).

Hence `‖dv₂‖ ≤ (1 + 3Λ/l) ‖dv₁‖` where `Λ` bounds the entries of `C₁`, `C₂` and `l ≤ (C₂)₀₀`
(`covector_le_of_face`). By compactness of the closed chart cores and finiteness of the atlas,
`Λ`, `l` are uniform (`exists_face_covector_constant`).

* `covector_le_of_face` : the pointwise linear algebra.
* `face_tangential_covector_eq` : equal tangential components on the chart face.
* `exists_face_covector_constant` : a uniform `Λ₀` with `‖dv₂‖ ≤ Λ₀ ‖dv₁‖` on all chart faces,
  for every pair `v₁, v₂` with equal boundary values and equal face currents.
* `exists_secondSolution_face_bound` : the surface-2 solution of
  `exists_secondSolution_sameFaceCurrent_ball` satisfies it.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

/-- **Step 1, the linear algebra at a face point.** If the tangential components agree,
`ξ₂ 1 = ξ₁ 1`, and the conormal currents agree, `(A₁ ξ₁)₀ = (A₂ ξ₂)₀`, where the entries of
`A₁, A₂` are bounded by `Λ` and `l ≤ (A₂)₀₀` with `l > 0`, then `‖ξ₂‖ ≤ (1 + 3Λ/l) ‖ξ₁‖`. -/
theorem covector_le_of_face {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ} {ξ₁ ξ₂ : Fin 2 → ℝ} {Λ l : ℝ}
    (hl : 0 < l) (hl₂ : l ≤ A₂ 0 0) (hA₁ : ∀ i j, |A₁ i j| ≤ Λ) (hA₂ : ∀ i j, |A₂ i j| ≤ Λ)
    (ht : ξ₂ 1 = ξ₁ 1) (hn : (A₁ *ᵥ ξ₁) 0 = (A₂ *ᵥ ξ₂) 0) :
    ‖ξ₂‖ ≤ (1 + 3 * Λ / l) * ‖ξ₁‖ := by
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (hA₁ 0 0)
  have hx0 : |ξ₁ 0| ≤ ‖ξ₁‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm ξ₁ 0
  have hx1 : |ξ₁ 1| ≤ ‖ξ₁‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm ξ₁ 1
  have hn' : A₂ 0 0 * ξ₂ 0 = A₁ 0 0 * ξ₁ 0 + A₁ 0 1 * ξ₁ 1 - A₂ 0 1 * ξ₁ 1 := by
    simp only [mulVec, dotProduct, Fin.sum_univ_two] at hn
    rw [ht] at hn; linarith
  have hpos : 0 < A₂ 0 0 := hl.trans_le hl₂
  have hprod : ∀ a b : ℝ, |a| ≤ Λ → |b| ≤ ‖ξ₁‖ → |a * b| ≤ Λ * ‖ξ₁‖ := fun a b ha hb' => by
    rw [abs_mul]; exact mul_le_mul ha hb' (abs_nonneg _) hΛ
  have t1 := abs_le.mp (hprod _ _ (hA₁ 0 0) hx0)
  have t2 := abs_le.mp (hprod _ _ (hA₁ 0 1) hx1)
  have t3 := abs_le.mp (hprod _ _ (hA₂ 0 1) hx1)
  have hb : A₂ 0 0 * |ξ₂ 0| ≤ 3 * Λ * ‖ξ₁‖ := by
    have he : A₂ 0 0 * |ξ₂ 0| = |A₂ 0 0 * ξ₂ 0| := by
      rw [abs_mul, abs_of_pos hpos]
    rw [he, hn', abs_le]
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]
  have h0 : |ξ₂ 0| ≤ 3 * Λ / l * ‖ξ₁‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    have := mul_le_mul_of_nonneg_left hl₂ (abs_nonneg (ξ₂ 0))
    linarith
  have hc : 0 ≤ 3 * Λ / l * ‖ξ₁‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · simp only [Fin.zero_eta]; nlinarith [norm_nonneg ξ₁]
  · simp only [Fin.mk_one]; rw [ht]; nlinarith [norm_nonneg ξ₁]

local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

/-- The face curve `y ↦ (0, y)` has velocity `e₁`. -/
theorem hasDerivAt_face_curve (y : ℝ) :
    HasDerivAt (fun y' : ℝ => (chartProductCoordinates.symm (0, y') : E))
      (EuclideanSpace.single 1 1) y := by
  have hl : HasDerivAt (fun y' : ℝ => ((0 : ℝ), y')) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y (0 : ℝ)).prodMk (hasDerivAt_id y)
  have h := chartProductCoordinates.symm.hasFDerivAt.comp_hasDerivAt y hl
  refine h.congr_deriv ?_
  simpa using chartProductCoordinates_symm_zero_one

set_option backward.isDefEq.respectTransparency false in
omit [Fintype ι] in
include hc in
/-- **Equal tangential components on the chart face.** If `v₂ = v₁` on `∂M`, then at every face
point of the chart ball the `e₁`-components of the chart covectors agree. -/
theorem face_tangential_covector_eq {v₁ v₂ : M → ℝ}
    (hv₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₁) (hv₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₂)
    (hbd : ∀ x ∈ (𝓡∂ 2).boundary M, v₂ x = v₁ x) (k : ι) {y : ℝ}
    (hy : chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius) :
    surfaceChartCovector v₂ (c k) (chartProductCoordinates.symm (0, y)) 1 =
      surfaceChartCovector v₁ (c k) (chartProductCoordinates.symm (0, y)) 1 := by
  set K := (c k).coordinateClosure
  set q : E := chartProductCoordinates.symm (0, y)
  have hqK : q ∈ K := face_mem_coordinateClosure k hy
  rw [surfaceChartCovector_eq_fderivWithin hc hv₂ k hqK,
    surfaceChartCovector_eq_fderivWithin hc hv₁ k hqK]
  set φ : ℝ → E := fun y' => chartProductCoordinates.symm (0, y')
  have hφc : Continuous φ := chartProductCoordinates.symm.continuous.comp (by fun_prop)
  set S : Set ℝ := φ ⁻¹' ball (c k).center.val (c k).radius
  have hS : S ∈ 𝓝 y := (isOpen_ball.preimage hφc).mem_nhds hy
  have hSK : MapsTo φ S K := fun y' hy' => face_mem_coordinateClosure k hy'
  have hder : ∀ v : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v →
      HasDerivAt ((v ∘ (c k).coordinates.symm) ∘ φ)
        (fderivWithin ℝ (v ∘ (c k).coordinates.symm) K q (EuclideanSpace.single 1 1)) y := by
    intro v hv
    have hd : DifferentiableWithinAt ℝ (v ∘ (c k).coordinates.symm) K q :=
      ((DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hv k).differentiableOn
        (by simp)) q hqK
    have h := hd.hasFDerivWithinAt.comp_hasDerivWithinAt y
      (hasDerivAt_face_curve y).hasDerivWithinAt hSK
    exact h.hasDerivAt hS
  have heq : (v₂ ∘ (c k).coordinates.symm) ∘ φ =ᶠ[𝓝 y] (v₁ ∘ (c k).coordinates.symm) ∘ φ := by
    filter_upwards [hS] with y' hy'
    exact hbd _ (face_mem_boundary hc k hy')
  exact (hder v₂ hv₂).unique ((hder v₁ hv₁).congr_of_eventuallyEq heq)

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- Uniform constants for a conductivity density over the closed chart cores: entry bound `Λ`
and a lower bound `l > 0` for the `(0,0)` entry. -/
theorem exists_density_constants (C : SurfaceConductivityDensity c) :
    ∃ Λ l : ℝ, 0 < l ∧ (∀ k, ∀ x ∈ (c k).coordinateClosure, ∀ i j, |C.coeff k x i j| ≤ Λ) ∧
      ∀ k, ∀ x ∈ (c k).coordinateClosure, l ≤ C.coeff k x 0 0 := by
  have hent : ∀ k i j, ContinuousOn (fun x => C.coeff k x i j) (c k).coordinateClosure :=
    fun k i j => (continuous_id.matrix_elem i j).comp_continuousOn (C.continuousOn k)
  have hb : ∀ k (i j : Fin 2), ∃ B, ∀ x ∈ (c k).coordinateClosure, ‖C.coeff k x i j‖ ≤ B :=
    fun k i j => (c k).isCompact_coordinateClosure.exists_bound_of_continuousOn (hent k i j)
  choose B hB using hb
  have hlow : ∀ k, ∃ lk : ℝ, 0 < lk ∧ ∀ x ∈ (c k).coordinateClosure, lk ≤ C.coeff k x 0 0 := by
    intro k
    rcases ((c k).coordinateClosure).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨x₀, hx₀, hmin⟩ :=
      (c k).isCompact_coordinateClosure.exists_isMinOn h (hent k 0 0)
    exact ⟨_, (C.posDef k x₀ hx₀).diag_pos, fun x hx => hmin hx⟩
  choose lk hlk0 hlk using hlow
  have hsum0 : 0 ≤ ∑ k, (lk k)⁻¹ := Finset.sum_nonneg fun k _ => (inv_pos.2 (hlk0 k)).le
  refine ⟨∑ k, ∑ i, ∑ j, |B k i j|, (1 + ∑ k, (lk k)⁻¹)⁻¹, by positivity, ?_, ?_⟩
  · intro k x hx i j
    have h1 : |B k i j| ≤ ∑ j', |B k i j'| :=
      Finset.single_le_sum (f := fun j' => |B k i j'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h2 : ∑ j', |B k i j'| ≤ ∑ i', ∑ j', |B k i' j'| :=
      Finset.single_le_sum (f := fun i' => ∑ j', |B k i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 : ∑ i', ∑ j', |B k i' j'| ≤ ∑ k', ∑ i', ∑ j', |B k' i' j'| :=
      Finset.single_le_sum (f := fun k' => ∑ i', ∑ j', |B k' i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)
    have h0 := hB k i j x hx
    rw [Real.norm_eq_abs] at h0
    exact h0.trans ((le_abs_self _).trans (h1.trans (h2.trans h3)))
  · intro k x hx
    refine le_trans ?_ (hlk k x hx)
    have h1 : (lk k)⁻¹ ≤ ∑ k', (lk k')⁻¹ :=
      Finset.single_le_sum (f := fun k' => (lk k')⁻¹) (fun k' _ => (inv_pos.2 (hlk0 k')).le)
        (Finset.mem_univ k)
    rw [inv_le_comm₀ (by positivity) (hlk0 k)]
    linarith

include hc in
/-- **Step 1 on the surface, with a uniform constant.** There is `Λ₀ ≥ 1` such that for all
smooth `v₁, v₂` with `v₂ = v₁` on `∂M` and equal face currents `(C₁ dv₁)₀ = (C₂ dv₂)₀` on all
chart faces, `‖dv₂‖ ≤ Λ₀ ‖dv₁‖` at every face point of every chart ball. -/
theorem exists_face_covector_constant (C₁ C₂ : SurfaceConductivityDensity c) :
    ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ v₁ v₂ : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₁ →
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₂ → (∀ x ∈ (𝓡∂ 2).boundary M, v₂ x = v₁ x) →
      (∀ j, ∀ y, chartProductCoordinates.symm (0, y) ∈ ball (c j).center.val (c j).radius →
        (C₁.coeff j (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector v₁ (c j) (chartProductCoordinates.symm (0, y))) 0 =
          (C₂.coeff j (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector v₂ (c j) (chartProductCoordinates.symm (0, y))) 0) →
      ∀ k y, chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius →
        ‖surfaceChartCovector v₂ (c k) (chartProductCoordinates.symm (0, y))‖ ≤
          Λ₀ * ‖surfaceChartCovector v₁ (c k) (chartProductCoordinates.symm (0, y))‖ := by
  obtain ⟨Λ₁, -, -, hΛ₁, -⟩ := exists_density_constants C₁
  obtain ⟨Λ₂, l, hl, hΛ₂, hl₂⟩ := exists_density_constants C₂
  set Λ := max Λ₁ Λ₂
  have h3 : 0 ≤ 3 * max Λ 0 / l := by positivity
  refine ⟨1 + 3 * max Λ 0 / l, by linarith, ?_⟩
  intro v₁ v₂ hv₁ hv₂ hbd hcur k y hy
  have hqK := face_mem_coordinateClosure k hy
  exact covector_le_of_face hl (hl₂ k _ hqK)
    (fun i j => ((hΛ₁ k _ hqK i j).trans (le_max_left _ _)).trans (le_max_left _ _))
    (fun i j => ((hΛ₂ k _ hqK i j).trans (le_max_right _ _)).trans (le_max_left _ _))
    (face_tangential_covector_eq hc hv₁ hv₂ hbd k hy) (hcur k y hy)

variable (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

include hc horient in
/-- **Step 1 for the surface-2 solution.** With the uniform constant `Λ₀` of
`exists_face_covector_constant` (depending only on `C₁, C₂`), every surface-1 solution `v₁` has a
surface-2 solution `v₂` (`exists_secondSolution_sameFaceCurrent_ball`: smooth, `C₂`-harmonic,
`v₂ = v₁` on `∂M`) with `‖dv₂‖ ≤ Λ₀ ‖dv₁‖` at every face point of every chart ball. -/
theorem exists_secondSolution_face_bound [CompactSpace M] [PreconnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) :
    ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ v₁ : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₁ →
      (∀ k, ∀ q ∈ (c k).domain,
        chartDivergence (fun x => C₁.coeff k x *ᵥ surfaceChartCovector v₁ (c k) x) q = 0) →
      ∃ v₂ : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₂ ∧
        (∀ k, ∀ q ∈ (c k).domain,
          chartDivergence (fun x => C₂.coeff k x *ᵥ surfaceChartCovector v₂ (c k) x) q = 0) ∧
        (∀ x ∈ (𝓡∂ 2).boundary M, v₂ x = v₁ x) ∧
        ∀ k y, chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius →
          ‖surfaceChartCovector v₂ (c k) (chartProductCoordinates.symm (0, y))‖ ≤
            Λ₀ * ‖surfaceChartCovector v₁ (c k) (chartProductCoordinates.symm (0, y))‖ := by
  obtain ⟨Λ₀, hΛ₀, hb⟩ := exists_face_covector_constant hc C₁ C₂
  refine ⟨Λ₀, hΛ₀, fun v₁ hv₁ hdiv₁ => ?_⟩
  obtain ⟨v₂, hv₂, hdiv₂, hbd, hcur⟩ := exists_secondSolution_sameFaceCurrent_ball hc horient
    hcover root hroot C₁ C₂ h₁ h₂ hDN hv₁ hdiv₁
  exact ⟨v₂, hv₂, hdiv₂, hbd, hb v₁ v₂ hv₁ hv₂ hbd hcur⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.covector_le_of_face
#print axioms PLaplaceGenus.face_tangential_covector_eq
#print axioms PLaplaceGenus.exists_density_constants
#print axioms PLaplaceGenus.exists_face_covector_constant
#print axioms PLaplaceGenus.exists_secondSolution_face_bound
