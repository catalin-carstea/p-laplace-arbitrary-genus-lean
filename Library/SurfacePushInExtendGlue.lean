import SurfacePushInRiemann

/-!
# Gluing local positive densities into an open conformal density

A `LocalPosDensity c W` is a family of chart coefficients on an open set `W` of the surface
interior, smooth and positive definite on `(c i).openDomain W`, transforming as densities on
the overlaps. It need not have determinant one.

Given finitely many local densities `S k` on open sets `W k` and smooth functions `ρ k ≥ 0`
with `tsupport (ρ k) ⊆ W k`, the convex combination `∑ k, ρ k • S k` is a positive density on
`U = {x | 0 < ∑ k, ρ k x}` (positive definiteness is convex), and its normalization
`normalizedDensity (∑ k, ρ k • S k)` is an `OpenConformalDensity c U`
(`glueDensity`). The transformation law is linear in the density and commutes with the
normalization, so it holds for the glued coefficients automatically. If all `S k` agree with
the coefficients of an open conformal density `P` on `V`, so does the glued density on `U ∩ V`
(`glueDensity_coeff_eq`).
-/

open Set Filter Matrix TopologicalSpace Function
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- A smooth positive (not necessarily determinant-one) density on an open set `W` of the
interior, read in the charts of `c`. -/
structure LocalPosDensity (c : ι → RelativelyCompactSurfaceChart M) (W : Set M) where
  coeff : ι → ChartPlane → Mat₂
  contDiffOn : ∀ i k l, ContDiffOn ℝ ∞ (fun q => coeff i q k l) ((c i).openDomain W)
  posDef : ∀ i, ∀ q ∈ (c i).openDomain W, (coeff i q).PosDef
  change_coordinates : ∀ i j q, q ∈ (c i).overlapInterior (c j) → q ∈ (c i).openDomain W →
    coeff j ((c i).coordinateChange (c j) q) =
      densityPush (euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) q)) (coeff i q)

/-- An open conformal density is a local positive density. -/
def OpenConformalDensity.toLocal {U : Opens M} (P : OpenConformalDensity c U) :
    LocalPosDensity c (U : Set M) where
  coeff := P.coeff
  contDiffOn := P.contDiffOn
  posDef := P.posDef
  change_coordinates i j q hq hqU := P.change_coordinates i j q hq hqU

/-! ### Algebra -/

theorem densityPush_add (J A B : Mat₂) :
    densityPush J (A + B) = densityPush J A + densityPush J B := by
  simp only [densityPush, Matrix.mul_add, Matrix.add_mul, smul_add]

theorem densityPush_smul (J A : Mat₂) (t : ℝ) :
    densityPush J (t • A) = t • densityPush J A := by
  simp only [densityPush, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]

theorem densityPush_sum {κ : Type*} (s : Finset κ) (J : Mat₂) (A : κ → Mat₂) :
    densityPush J (∑ k ∈ s, A k) = ∑ k ∈ s, densityPush J (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [densityPush]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, densityPush_add, ih]

theorem normalizedDensity_densityPush {J A : Mat₂} (hJ : 0 < J.det) :
    normalizedDensity (densityPush J A) = densityPush J (normalizedDensity A) :=
  normalizedDensity_change_coordinates hJ

theorem normalizedDensity_smul_of_det_one {A : Mat₂} (hA : A.det = 1) {t : ℝ} (ht : 0 < t) :
    normalizedDensity (t • A) = A := by
  unfold normalizedDensity
  rw [Matrix.det_smul, hA, Fintype.card_fin, mul_one, Real.sqrt_sq ht.le, smul_smul,
    inv_mul_cancel₀ ht.ne', one_smul]

theorem normalizedDensity_posDef {A : Mat₂} (hA : A.PosDef) : (normalizedDensity A).PosDef :=
  hA.smul (inv_pos.2 (Real.sqrt_pos.2 hA.det_pos))

/-- A convex-type combination of positive definite matrices, with at least one positive weight,
is positive definite. -/
theorem posDef_weighted_sum {κ : Type*} [Fintype κ] {w : κ → ℝ} {A : κ → Mat₂}
    (hw : ∀ k, 0 ≤ w k) (hA : ∀ k, 0 < w k → (A k).PosDef) (hpos : 0 < ∑ k, w k) :
    (∑ k, w k • A k).PosDef := by
  classical
  obtain ⟨k₀, -, hk₀⟩ : ∃ k ∈ (Finset.univ : Finset κ), 0 < w k := by
    by_contra h
    push Not at h
    exact absurd (Finset.sum_nonpos h) (not_le.2 hpos)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  refine ((hA k₀ hk₀).smul hk₀).add_posSemidef (posSemidef_sum _ fun k _ => ?_)
  rcases (hw k).eq_or_lt with h | h
  · rw [← h, zero_smul]; exact PosSemidef.zero
  · exact (hA k h).posSemidef.smul h.le

/-! ### Charts -/

theorem contDiffAt_comp_coordinates_symm {i : ι} (hc : (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {ρ : M → ℝ} (hρ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ρ) {y : M} (hy : y ∈ (c i).chart.source)
    (hyint : y ∈ (𝓡∂ 2).interior M) :
    ContDiffAt ℝ ∞ (fun q => ρ ((c i).coordinates.symm q)) ((c i).coordinates y) := by
  have hs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞
      ((c i).chart.extend (𝓡∂ 2)).symm ((𝓡∂ 2) '' (c i).chart.target) :=
    contMDiffOn_extend_symm (IsManifold.subset_maximalAtlas hc)
  have h := (hρ.comp_contMDiffOn hs).contDiffOn
  have hn : (c i).chart.extend (𝓡∂ 2) '' (c i).chart.source ∈ 𝓝 ((c i).coordinates y) :=
    (c i).chart.extend_image_nhds_mem_nhds_of_mem_interior_range hy
      (SurfacePushIn.extend_mem_interior_range hc hy hyint) ((c i).chart.open_source.mem_nhds hy)
  have hsub : (c i).chart.extend (𝓡∂ 2) '' (c i).chart.source ⊆ (𝓡∂ 2) '' (c i).chart.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(c i).chart x, (c i).chart.map_source hx, rfl⟩
  exact h.contDiffAt (mem_of_superset hn hsub)

theorem mem_openDomain_of_mem {i : ι} {W : Set M} {y : M} (hy : y ∈ (c i).source) (hyW : y ∈ W) :
    (c i).coordinates y ∈ (c i).openDomain W :=
  ⟨y, ⟨hy, hyW⟩, rfl⟩

/-! ### The glued density -/

variable {κ : Type*} [Fintype κ] {W : κ → Set M}

/-- The set where the weights do not all vanish. -/
def glueSet (ρ : κ → M → ℝ) : Set M := {x | 0 < ∑ k, ρ k x}

/-- The glued coefficients: the normalization of the weighted sum. -/
def glueCoeff (S : ∀ k, LocalPosDensity c (W k)) (ρ : κ → M → ℝ) (i : ι) (q : ChartPlane) :
    Mat₂ :=
  normalizedDensity (∑ k, ρ k ((c i).coordinates.symm q) • (S k).coeff i q)

/-- The unnormalized weighted sum. -/
def glueSum (S : ∀ k, LocalPosDensity c (W k)) (ρ : κ → M → ℝ) (i : ι) (q : ChartPlane) :
    Mat₂ :=
  ∑ k, ρ k ((c i).coordinates.symm q) • (S k).coeff i q

section Glue

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (hWo : ∀ k, IsOpen (W k)) (hWi : ∀ k, W k ⊆ (𝓡∂ 2).interior M)
  {ρ : κ → M → ℝ} (hρ : ∀ k, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (ρ k)) (hρ0 : ∀ k x, 0 ≤ ρ k x)
  (hρW : ∀ k, tsupport (ρ k) ⊆ W k)

include hρW in
theorem mem_W_of_ne_zero {k : κ} {x : M} (h : ρ k x ≠ 0) : x ∈ W k :=
  hρW k (subset_tsupport _ h)

include hρ in
theorem isOpen_glueSet : IsOpen (glueSet ρ) :=
  isOpen_lt continuous_const
    (continuous_finsetSum _ fun k _ => (hρ k).continuous)

include hWi hρ0 hρW in
theorem glueSet_subset_interior : glueSet ρ ⊆ (𝓡∂ 2).interior M := by
  intro x hx
  obtain ⟨k, -, hk⟩ : ∃ k ∈ (Finset.univ : Finset κ), 0 < ρ k x := by
    by_contra h
    push Not at h
    exact absurd (Finset.sum_nonpos h) (not_le.2 hx)
  exact hWi k (mem_W_of_ne_zero hρW hk.ne')

/-- The glued set as an open set. -/
def glueOpens : Opens M := ⟨glueSet ρ, isOpen_glueSet hρ⟩

include hρW in
theorem mem_openDomain_W {i : ι} {k : κ} {U : Set M} {q : ChartPlane}
    (hq : q ∈ (c i).openDomain U) (h : ρ k ((c i).coordinates.symm q) ≠ 0) :
    q ∈ (c i).openDomain (W k) := by
  obtain ⟨⟨hs, -⟩, hq'⟩ := (c i).coordinates_symm_mem_of_mem_openDomain hq
  rw [← hq']
  exact mem_openDomain_of_mem hs (mem_W_of_ne_zero hρW h)

include hρ0 hρW in
theorem glueSum_posDef (S : ∀ k, LocalPosDensity c (W k)) {i : ι} {q : ChartPlane}
    (hq : q ∈ (c i).openDomain (glueSet ρ)) : (glueSum S ρ i q).PosDef := by
  obtain ⟨⟨-, hU⟩, -⟩ := (c i).coordinates_symm_mem_of_mem_openDomain hq
  exact posDef_weighted_sum (fun k => hρ0 k _)
    (fun k hk => (S k).posDef i q (mem_openDomain_W hρW hq hk.ne')) hU

include hc hWo hWi hρ hρ0 hρW in
theorem glueSum_entry_contDiffAt (S : ∀ k, LocalPosDensity c (W k)) {i : ι} {q₀ : ChartPlane}
    (hq₀ : q₀ ∈ (c i).openDomain (glueSet ρ)) (m l : Fin 2) :
    ContDiffAt ℝ ∞ (fun q => glueSum S ρ i q m l) q₀ := by
  obtain ⟨⟨hs, hU⟩, hq'⟩ := (c i).coordinates_symm_mem_of_mem_openDomain hq₀
  set y := (c i).coordinates.symm q₀ with hydef
  have hyc : y ∈ (c i).chart.source := (c i).source_subset hs
  have hyint : y ∈ (𝓡∂ 2).interior M := glueSet_subset_interior hWi hρ0 hρW hU
  have he : (fun q => glueSum S ρ i q m l) =
      fun q => ∑ k, ρ k ((c i).coordinates.symm q) * (S k).coeff i q m l := by
    funext q
    simp only [glueSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [he]
  refine ContDiffAt.sum fun k _ => ?_
  by_cases hyW : y ∈ W k
  · have hρc : ContDiffAt ℝ ∞ (fun q => ρ k ((c i).coordinates.symm q)) q₀ := by
      have := contDiffAt_comp_coordinates_symm (hc i) (hρ k) hyc hyint
      rwa [hq'] at this
    have hdom : q₀ ∈ (c i).openDomain (W k) := by
      rw [← hq']; exact mem_openDomain_of_mem hs hyW
    have hA : ContDiffAt ℝ ∞ (fun q => (S k).coeff i q m l) q₀ :=
      ((S k).contDiffOn i m l).contDiffAt
        (((c i).isOpen_openDomain (hc i) (hWo k) (hWi k)).mem_nhds hdom)
    exact hρc.mul hA
  · have hyT : y ∉ tsupport (ρ k) := fun h => hyW (hρW k h)
    have hcont : ContinuousAt (c i).coordinates.symm q₀ := by
      have := (c i).chart.continuousAt_extend_symm (I := 𝓡∂ 2) hyc
      rwa [hq'] at this
    have hev : (fun q => ρ k ((c i).coordinates.symm q) * (S k).coeff i q m l) =ᶠ[𝓝 q₀]
        fun _ => 0 := by
      filter_upwards [hcont.preimage_mem_nhds ((isClosed_tsupport (ρ k)).isOpen_compl.mem_nhds hyT)]
        with q hq
      rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

include hc hWo hWi hρ hρ0 hρW in
theorem glueCoeff_contDiffAt (S : ∀ k, LocalPosDensity c (W k)) {i : ι} {q₀ : ChartPlane}
    (hq₀ : q₀ ∈ (c i).openDomain (glueSet ρ)) (m l : Fin 2) :
    ContDiffAt ℝ ∞ (fun q => glueCoeff S ρ i q m l) q₀ := by
  have hE : EntrySmoothAt (glueSum S ρ i) univ q₀ := fun a b =>
    (glueSum_entry_contDiffAt hc hWo hWi hρ hρ0 hρW S hq₀ a b).contDiffWithinAt
  have hdet := (glueSum_posDef hρ0 hρW S hq₀).det_pos
  have hsq : ContDiffWithinAt ℝ ∞ (fun q => (Real.sqrt (glueSum S ρ i q).det)⁻¹) univ q₀ :=
    (hE.det.sqrt hdet.ne').inv (Real.sqrt_pos.2 hdet).ne'
  have h := EntrySmoothAt.smul hsq hE m l
  exact contDiffWithinAt_univ.1 h

include hρW in
theorem glueSum_change_coordinates (S : ∀ k, LocalPosDensity c (W k))
    {i j : ι} {q : ChartPlane} (hq : q ∈ (c i).overlapInterior (c j))
    (hqU : q ∈ (c i).openDomain (glueSet ρ)) :
    glueSum S ρ j ((c i).coordinateChange (c j) q) =
      densityPush (euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) q))
        (glueSum S ρ i q) := by
  have hsym : (c j).coordinates.symm ((c i).coordinateChange (c j) q) =
      (c i).coordinates.symm q := by
    obtain ⟨y, hy, rfl⟩ := hq
    have hyi : y ∈ (c i).chart.source := (c i).source_subset hy.1.1
    have hyj : y ∈ (c j).chart.source := (c j).source_subset hy.1.2
    rw [coordinateChange_coordinates hy.1.1, (c j).chart.extend_left_inv hyj,
      (c i).chart.extend_left_inv hyi]
  unfold glueSum
  rw [densityPush_sum, hsym]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [densityPush_smul]
  by_cases h : ρ k ((c i).coordinates.symm q) = 0
  · rw [h, zero_smul, zero_smul]
  · rw [(S k).change_coordinates i j q hq (mem_openDomain_W hρW hqU h)]

/-- **The glued conformal density.** -/
def glueDensity (hA : OrientedSurfaceCover c) (S : ∀ k, LocalPosDensity c (W k)) :
    OpenConformalDensity c (glueOpens hρ) where
  subset_interior := glueSet_subset_interior hWi hρ0 hρW
  coeff := glueCoeff S ρ
  contDiffOn i k l q hq :=
    (glueCoeff_contDiffAt hA.mem_atlas hWo hWi hρ hρ0 hρW S hq k l).contDiffWithinAt
  posDef i q hq := normalizedDensity_posDef (glueSum_posDef hρ0 hρW S hq)
  det_eq_one i q hq := normalizedDensity_det (glueSum_posDef hρ0 hρW S hq)
  change_coordinates i j q hq hqU := by
    dsimp only
    change normalizedDensity (glueSum S ρ j _) = _
    rw [glueSum_change_coordinates hρW S hq hqU,
      normalizedDensity_densityPush (overlap_jacobian_det_pos hA.mem_atlas hA.orient hq)]
    rfl

theorem glueDensity_coeff (hA : OrientedSurfaceCover c) (S : ∀ k, LocalPosDensity c (W k)) :
    (glueDensity hWo hWi hρ hρ0 hρW hA S).coeff = glueCoeff S ρ := rfl

include hρ0 hρW in
/-- **Agreement.** If every local density agrees with the coefficients of an open conformal
density `P` where both are defined, so does the glued density. -/
theorem glueCoeff_eq {V : Opens M} (P : OpenConformalDensity c V) (S : ∀ k, LocalPosDensity c (W k))
    (hagree : ∀ k i, ∀ q ∈ (c i).openDomain (W k ∩ (V : Set M)), (S k).coeff i q = P.coeff i q)
    {i : ι} {q : ChartPlane} (hq : q ∈ (c i).openDomain (glueSet ρ ∩ (V : Set M))) :
    glueCoeff S ρ i q = P.coeff i q := by
  obtain ⟨⟨hs, hU, hV⟩, hq'⟩ := (c i).coordinates_symm_mem_of_mem_openDomain hq
  have hsum : glueSum S ρ i q = (∑ k, ρ k ((c i).coordinates.symm q)) • P.coeff i q := by
    unfold glueSum
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : ρ k ((c i).coordinates.symm q) = 0
    · rw [h, zero_smul, zero_smul]
    · rw [hagree k i q (by
        rw [← hq']; exact mem_openDomain_of_mem hs ⟨mem_W_of_ne_zero hρW h, hV⟩)]
  have hPq : q ∈ (c i).openDomain (V : Set M) := by
    rw [← hq']; exact mem_openDomain_of_mem hs hV
  change normalizedDensity (glueSum S ρ i q) = _
  rw [hsum]; exact normalizedDensity_smul_of_det_one (P.det_eq_one i q hPq) hU

end Glue

end PLaplaceGenus

#print axioms PLaplaceGenus.glueDensity
#print axioms PLaplaceGenus.glueCoeff_eq
