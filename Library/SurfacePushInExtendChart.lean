import SurfacePushInExtendSeeley
import SurfacePushInExtendCover

/-!
# Reading an interior density in an arbitrary atlas chart, up to the boundary

* `densityPushAbs J A = |det J|⁻¹ • J A Jᵀ`: the density push without orientation; it agrees
  with `densityPush` for `det J > 0`, is multiplicative in `J` and preserves positivity.
* `atlasReading c e k N z` : the coefficient `N_k` (smooth up to the boundary) read in the chart
  `e` of the maximal atlas, through the transition `e → c k`, with the one-sided Jacobian.
* `exists_atlasReading_smooth` : near a point of `(c k).source ∩ e.source` the reading is
  entrywise smooth and positive definite on a closed relative ball of the half-plane.
* `atlasReading_eq_of_interior` : at interior points the one-sided Jacobian is the Jacobian of
  the transition.
-/

open Set Filter Matrix TopologicalSpace Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### The unoriented density push -/

/-- The density push without orientation: `|det J|⁻¹ • J A Jᵀ`. -/
def densityPushAbs (J A : Mat₂) : Mat₂ := |J.det|⁻¹ • (J * A * Jᵀ)

theorem densityPushAbs_eq {J : Mat₂} (hJ : 0 < J.det) (A : Mat₂) :
    densityPushAbs J A = densityPush J A := by
  simp only [densityPushAbs, densityPush, abs_of_pos hJ]

theorem densityPushAbs_mul (K J A : Mat₂) :
    densityPushAbs (K * J) A = densityPushAbs K (densityPushAbs J A) := by
  simp only [densityPushAbs, Matrix.det_mul, abs_mul, mul_inv, Matrix.transpose_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

theorem posDef_densityPushAbs {J A : Mat₂} (hJ : J.det ≠ 0) (hA : A.PosDef) :
    (densityPushAbs J A).PosDef := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ
  have hK : IsUnit J := (Matrix.isUnit_iff_isUnit_det J).2 hu
  have hP : (J * A * Jᵀ).PosDef := by
    have := hA.conjTranspose_mul_mul_same (B := Jᵀ) ?_
    · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
    · rw [Matrix.mulVec_injective_iff_isUnit]
      exact (Matrix.isUnit_transpose J).2 hK
  exact hP.smul (inv_pos.2 (abs_pos.2 hJ))

theorem EntrySmoothAt.densityPushAbs {s : Set E2} {q : E2} {J A : E2 → Mat₂}
    (hJ : EntrySmoothAt J s q) (hA : EntrySmoothAt A s q) (hd : (J q).det ≠ 0) :
    EntrySmoothAt (fun w => PLaplaceGenus.densityPushAbs (J w) (A w)) s q := by
  unfold PLaplaceGenus.densityPushAbs
  have habs : ContDiffWithinAt ℝ ∞ (fun w => |(J w).det|) s q :=
    ContDiffAt.comp_contDiffWithinAt (g := fun r : ℝ => |r|) (f := fun w => (J w).det) q
      (contDiffAt_abs hd) hJ.det
  exact EntrySmoothAt.smul (habs.inv (abs_pos.2 hd).ne') ((hJ.mul hA).mul hJ.transpose)

theorem EntrySmoothAt.densityPush' {s : Set E2} {q : E2} {J A : E2 → Mat₂}
    (hJ : EntrySmoothAt J s q) (hA : EntrySmoothAt A s q) (hd : (J q).det ≠ 0) :
    EntrySmoothAt (fun w => PLaplaceGenus.densityPush (J w) (A w)) s q := by
  unfold PLaplaceGenus.densityPush
  exact EntrySmoothAt.smul (hJ.det.inv hd) ((hJ.mul hA).mul hJ.transpose)

/-- Entries of the Jacobian matrix of a smooth family of linear maps. -/
theorem entrySmoothAt_euclideanJacobian {s : Set E2} {q : E2} {F : E2 → E2 →L[ℝ] E2}
    (hF : ContDiffWithinAt ℝ ∞ F s q) : EntrySmoothAt (fun w => euclideanJacobian (F w)) s q := by
  intro m l'
  let Λ : (E2 →L[ℝ] E2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj m : E2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ E2 (EuclideanSpace.basisFun (Fin 2) ℝ l'))
  refine (Λ.contDiff.comp_contDiffWithinAt hF).congr_of_eventuallyEq
    (Eventually.of_forall fun w => ?_) ?_
  · simp only [euclideanJacobian_apply]; rfl
  · simp only [euclideanJacobian_apply]; rfl

/-! ### Reading in an atlas chart -/

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- The coefficient `N_k` read in the chart `e` (one-sided Jacobian of the transition
`c k → e`). -/
def atlasReading (c : ι → RelativelyCompactSurfaceChart M)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (k : ι) (N : InteriorConformalDensity c)
    (z : E2) : Mat₂ :=
  densityPushAbs
    (euclideanJacobian (fderivWithin ℝ ((𝓡∂ 2).extendCoordChange (c k).chart e)
      ((𝓡∂ 2).extendCoordChange (c k).chart e).source
      ((𝓡∂ 2).extendCoordChange e (c k).chart z)))
    (N.coeff k ((𝓡∂ 2).extendCoordChange e (c k).chart z))

theorem det_jacobian_extendCoordChange_ne_zero {e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (he' : e' ∈ atlas (EuclideanHalfSpace 2) M) {w : E2}
    (hw : w ∈ ((𝓡∂ 2).extendCoordChange e e').source) :
    (euclideanJacobian (fderivWithin ℝ ((𝓡∂ 2).extendCoordChange e e')
      ((𝓡∂ 2).extendCoordChange e e').source w)).det ≠ 0 := by
  obtain ⟨L, hL⟩ := (𝓡∂ 2).isInvertible_fderivWithin_extendCoordChange (n := ∞) (by simp)
    (IsManifold.subset_maximalAtlas he) (IsManifold.subset_maximalAtlas he') hw
  rw [← hL]
  exact SurfacePushIn.det_euclideanJacobian_ne_zero_of_bijective L.bijective

/-- **Smoothness of the atlas reading up to the boundary.** -/
theorem exists_atlasReading_smooth (hA : OrientedSurfaceCover c) {N : InteriorConformalDensity c}
    (hNs : ∀ k a b, ContDiffOn ℝ ∞ (fun q => N.coeff k q a b) (c k).coordinateClosure)
    (hNp : ∀ k, ∀ q ∈ (c k).coordinateClosure, (N.coeff k q).PosDef)
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)} (he : e ∈ atlas (EuclideanHalfSpace 2) M)
    {k : ι} {p : M} (hpk : p ∈ (c k).source) (hpe : p ∈ e.source) :
    ∃ R > 0, (∀ a b, ContDiffOn ℝ ∞ (fun z => atlasReading c e k N z a b)
        (closedBall (e.extend (𝓡∂ 2) p) R ∩ {z | 0 ≤ (z - e.extend (𝓡∂ 2) p) 0})) ∧
      ∀ z ∈ closedBall (e.extend (𝓡∂ 2) p) R ∩ {z | 0 ≤ (z - e.extend (𝓡∂ 2) p) 0},
        (atlasReading c e k N z).PosDef := by
  have hk := hA.mem_atlas k
  set T := (𝓡∂ 2).extendCoordChange e (c k).chart with hT
  set Ti := (𝓡∂ 2).extendCoordChange (c k).chart e with hTi
  set E := e.extend (𝓡∂ 2) with hE
  set G := T.source ∩ {z | E.symm z ∈ (c k).source} with hG
  have hpk' : p ∈ (c k).chart.source := (c k).source_subset hpk
  have hGn : G ∈ 𝓝[range (𝓡∂ 2)] E p := by
    refine inter_mem ((𝓡∂ 2).extendCoordChange_source_mem_nhdsWithin' hpe hpk') ?_
    refine mem_nhdsWithin_of_mem_nhds ((e.continuousAt_extend_symm hpe).preimage_mem_nhds ?_)
    rw [e.extend_left_inv hpe]
    exact (c k).isOpen_source.mem_nhds hpk
  obtain ⟨ε, hε, hεG⟩ := Metric.mem_nhdsWithin_iff.1 hGn
  have hp0 : 0 ≤ E p 0 := by
    have h : E p ∈ range (𝓡∂ 2) := ⟨e p, rfl⟩
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  set S := closedBall (E p) (ε / 2) ∩ {z | 0 ≤ (z - E p) 0} with hS
  have hSG : S ⊆ G := by
    intro z hz
    apply hεG
    refine ⟨closedBall_subset_ball (half_lt_self hε) hz.1, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    have h := hz.2
    simp only [mem_ofPred_eq, PiLp.sub_apply] at h ⊢
    linarith
  have hTc : ContDiffOn ℝ ∞ T T.source :=
    (𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas he)
      (IsManifold.subset_maximalAtlas hk)
  have hTic : ContDiffOn ℝ ∞ Ti Ti.source :=
    (𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas hk)
      (IsManifold.subset_maximalAtlas he)
  have hJc : ContDiffOn ℝ ∞ (fun w => fderivWithin ℝ Ti Ti.source w) Ti.source :=
    hTic.fderivWithin (𝓡∂ 2).uniqueDiffOn_extendCoordChange_source (by simp)
  have hmapsTi : MapsTo T G Ti.source := fun z hz => T.map_source hz.1
  have hmapsCl : MapsTo T G (c k).coordinateClosure := fun z hz =>
    mem_image_of_mem _ (subset_closure hz.2)
  have hentry : ∀ z ∈ G, EntrySmoothAt (atlasReading c e k N) G z ∧
      (atlasReading c e k N z).PosDef := by
    intro z hz
    have hTz : ContDiffWithinAt ℝ ∞ T G z := (hTc z hz.1).mono inter_subset_left
    have hJ : EntrySmoothAt
        (fun w => euclideanJacobian (fderivWithin ℝ Ti Ti.source (T w))) G z :=
      entrySmoothAt_euclideanJacobian ((hJc (T z) (hmapsTi hz)).comp z hTz hmapsTi)
    have hNz : EntrySmoothAt (fun w => N.coeff k (T w)) G z := fun a b =>
      (hNs k a b (T z) (hmapsCl hz)).comp z hTz hmapsCl
    have hd := det_jacobian_extendCoordChange_ne_zero hk he (hmapsTi hz)
    exact ⟨hJ.densityPushAbs hNz hd, posDef_densityPushAbs hd (hNp k _ (hmapsCl hz))⟩
  refine ⟨ε / 2, half_pos hε, fun a b z hz => ?_, fun z hz => (hentry z (hSG hz)).2⟩
  exact ((hentry z (hSG hz)).1 a b).mono hSG

/-- At interior points the reading uses the Jacobian of the transition `c k → e`. -/
theorem atlasReading_eq_of_interior {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    {k : ι} (N : InteriorConformalDensity c) {x : M} (hxe : x ∈ e.source)
    (hxk : x ∈ (c k).chart.source) (hxint : x ∈ (𝓡∂ 2).interior M) (hk : (c k).chart ∈ atlas (EuclideanHalfSpace 2) M) :
    atlasReading c e k N (e.extend (𝓡∂ 2) x) =
      densityPushAbs (euclideanJacobian (fderiv ℝ (e.extend (𝓡∂ 2) ∘ (c k).coordinates.symm)
        ((c k).coordinates x))) (N.coeff k ((c k).coordinates x)) := by
  have hT : (𝓡∂ 2).extendCoordChange e (c k).chart (e.extend (𝓡∂ 2) x) = (c k).coordinates x := by
    show (c k).chart.extend (𝓡∂ 2) ((e.extend (𝓡∂ 2)).symm (e.extend (𝓡∂ 2) x)) = _
    rw [e.extend_left_inv hxe]
  have hsrc : ((𝓡∂ 2).extendCoordChange (c k).chart e).source ∈ 𝓝 ((c k).coordinates x) := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact (c k).chart.extend_image_nhds_mem_nhds_of_mem_interior_range hxk
      (SurfacePushIn.extend_mem_interior_range hk hxk hxint)
      (((c k).chart.open_source.inter e.open_source).mem_nhds ⟨hxk, hxe⟩)
  unfold atlasReading
  rw [hT, fderivWithin_of_mem_nhds hsrc]
  rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_atlasReading_smooth
#print axioms PLaplaceGenus.atlasReading_eq_of_interior
