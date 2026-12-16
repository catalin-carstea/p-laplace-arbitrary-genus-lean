import SurfacePulledBackDensity

/-!
# Regularity of the pulled-back coefficients on the closed cores

Proof of `PulledCoeffRegular`, hence of `OrientedPulledBackDensityPremise`.

* `surfaceMapJacobianWithin_det_ne_zero` : the one-sided chart Jacobian of a smooth
  diffeomorphism is invertible at every point of the chart, also at the boundary
  (within-chain rule with the reading of `Φ.symm`).
* `surfaceMapJacobianWithin_det_pos` : for an orientation-preserving `Φ`, its determinant
  is positive on the closure of the trimmed source (limit of interior positivity plus
  invertibility).
* `pulledCoeff_posDef` : the positivity half of `PulledCoeffRegular`.
* `densityPull_chart_independent_closure` : chart independence on the closed cores
  (limit of `densityPull_chart_independent`).
* `pulledCoeff_contDiffOn` : the smoothness half (locally a fixed-chart reading
  `pullReading`, entrywise smooth up to the boundary).
* `pulledCoeffRegular`, `orientedPulledBackDensityPremise` : both premises hold.
-/

open Set Filter Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

omit [T2Space M] in
/-- **Invertibility of the one-sided Jacobian.** -/
theorem surfaceMapJacobianWithin_det_ne_zero
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) {i j : ι} {x : M}
    (hx : x ∈ (c i).chart.source) (hΦx : Φ x ∈ (c j).chart.source) :
    (surfaceMapJacobianWithin c Φ i j x).det ≠ 0 := by
  let F := (c j).coordinates ∘ Φ ∘ (c i).coordinates.symm
  let G := (c i).coordinates ∘ Φ.symm ∘ (c j).coordinates.symm
  set z := (c i).coordinates x with hz
  have hzr : z ∈ range (𝓡∂ 2) := mem_range_self _
  have hFz : F z = (c j).coordinates (Φ x) := by
    simp only [F, z, Function.comp_apply]
    rw [(c i).chart.extend_left_inv hx]
  have hF : ContDiffWithinAt ℝ ∞ F (range (𝓡∂ 2)) z :=
    ((contMDiffAt_iff_chartReading (hc i) (hc j) hx hΦx).1 (Φ.contMDiff x)).2
  have hΦsx : Φ.symm (Φ x) ∈ (c i).chart.source := by rw [Φ.symm_apply_apply]; exact hx
  have hG : ContDiffWithinAt ℝ ∞ G (range (𝓡∂ 2)) (F z) := by
    rw [hFz]
    exact ((contMDiffAt_iff_chartReading (hc j) (hc i) hΦx hΦsx).1 (Φ.symm.contMDiff _)).2
  have hFd := (hF.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hGd := (hG.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hst : Tendsto F (𝓝[range (𝓡∂ 2)] z) (𝓝[range (𝓡∂ 2)] F z) :=
    tendsto_nhdsWithin_iff.2 ⟨hF.continuousWithinAt.tendsto,
      Eventually.of_forall fun w => by
        change (𝓡∂ 2) ((c j).chart _) ∈ range (𝓡∂ 2)
        exact mem_range_self _⟩
  have hcomp := hGd.comp_of_tendsto z hFd hst
  have hcont : ContinuousAt (Φ ∘ (c i).coordinates.symm) z :=
    Φ.continuous.continuousAt.comp ((c i).chart.continuousAt_extend_symm hx)
  have hval : (Φ ∘ (c i).coordinates.symm) z = Φ x := by
    simp only [z, Function.comp_apply]
    rw [(c i).chart.extend_left_inv hx]
  have hnhds : (c j).chart.source ∈ 𝓝 ((Φ ∘ (c i).coordinates.symm) z) := by
    rw [hval]; exact (c j).chart.open_source.mem_nhds hΦx
  have hid : id =ᶠ[𝓝[range (𝓡∂ 2)] z] G ∘ F := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hcont.preimage_mem_nhds hnhds),
      (c i).chart.extend_target_mem_nhdsWithin hx] with w hw hwt
    change w = (c i).coordinates (Φ.symm ((c j).coordinates.symm
      ((c j).coordinates (Φ ((c i).coordinates.symm w)))))
    rw [(c j).chart.extend_left_inv (I := 𝓡∂ 2) (show Φ ((c i).coordinates.symm w) ∈ _ from hw),
      Φ.symm_apply_apply, (c i).coordinates.right_inv hwt]
  have h₁ := hcomp.congr_of_eventuallyEq hid (hid.eq_of_nhdsWithin hzr)
  have h₂ := ((𝓡∂ 2).uniqueDiffOn z hzr).eq h₁ (hasFDerivWithinAt_id z _)
  have h₃ := congrArg euclideanJacobian h₂
  rw [euclideanJacobian_comp, euclideanJacobian_id] at h₃
  have h₄ := congrArg Matrix.det h₃
  rw [Matrix.det_mul, Matrix.det_one] at h₄
  exact right_ne_zero_of_mul_eq_one h₄

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem continuous_det_euclideanJacobian :
    Continuous fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
      (euclideanJacobian A).det := by
  refine Continuous.matrix_det (continuous_pi fun m => continuous_pi fun l => ?_)
  simp only [euclideanJacobian_apply]
  exact (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.basisFun (Fin 2) ℝ l)).continuous

/-- **Positivity of the one-sided Jacobian on the closed core.** For an
orientation-preserving smooth diffeomorphism the determinant is positive at every
point of the closure of the trimmed source whose image lies in the trimmed target chart.
It is nonnegative as a limit of interior values and nonzero by invertibility. -/
theorem surfaceMapJacobianWithin_det_pos
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hor : SurfaceOrientationPreserving c Φ) {i j : ι} {x : M}
    (hx : x ∈ closure (c i).source) (hΦx : Φ x ∈ (c j).source) :
    0 < (surfaceMapJacobianWithin c Φ i j x).det := by
  have hxc : x ∈ (c i).chart.source := (c i).compact_closure_source.2 hx
  have hΦxc : Φ x ∈ (c j).chart.source := (c j).source_subset hΦx
  refine lt_of_le_of_ne ?_ (surfaceMapJacobianWithin_det_ne_zero hc Φ hxc hΦxc).symm
  let F := (c j).coordinates ∘ Φ ∘ (c i).coordinates.symm
  set z := (c i).coordinates x with hz
  have hzr : z ∈ range (𝓡∂ 2) := mem_range_self _
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun w =>
    (euclideanJacobian (fderivWithin ℝ F (range (𝓡∂ 2)) w)).det
  have hF : ContDiffWithinAt ℝ ∞ F (range (𝓡∂ 2)) z :=
    ((contMDiffAt_iff_chartReading (hc i) (hc j) hxc hΦxc).1 (Φ.contMDiff x)).2
  have hg : ContinuousWithinAt g (range (𝓡∂ 2)) z :=
    continuous_det_euclideanJacobian.continuousAt.comp_continuousWithinAt
      ((hF.fderivWithin_right (m := 0) (𝓡∂ 2).uniqueDiffOn (by simp) hzr).continuousWithinAt)
  -- points of the interior domain whose image stays in the trimmed chart `j`
  let D : Set (EuclideanSpace ℝ (Fin 2)) := (c i).domain
  let W : Set (EuclideanSpace ℝ (Fin 2)) := {w | Φ ((c i).coordinates.symm w) ∈ (c j).source}
  have hcont : ContinuousAt (Φ ∘ (c i).coordinates.symm) z :=
    Φ.continuous.continuousAt.comp ((c i).chart.continuousAt_extend_symm hxc)
  have hval : (Φ ∘ (c i).coordinates.symm) z = Φ x := by
    simp only [z, Function.comp_apply]
    rw [(c i).chart.extend_left_inv hxc]
  have hW : W ∈ 𝓝 z := by
    have h : (c j).source ∈ 𝓝 ((Φ ∘ (c i).coordinates.symm) z) := by
      rw [hval]; exact (c j).isOpen_source.mem_nhds hΦx
    exact hcont.preimage_mem_nhds h
  have hzD : z ∈ closure D := by
    rw [← (c i).coordinateClosure_eq_closure_domain (hc i)]
    exact mem_image_of_mem _ hx
  have hzDW : z ∈ closure (D ∩ W) := by
    rw [mem_closure_iff_nhds] at hzD ⊢
    intro t ht
    obtain ⟨w, hwt, hwD⟩ := hzD (t ∩ W) (inter_mem ht hW)
    exact ⟨w, hwt.1, hwD, hwt.2⟩
  have hDr : D ∩ W ⊆ range (𝓡∂ 2) := by
    intro w hw
    have hw' : w ∈ (c i).coordinates '' ((c i).source ∩ (𝓡∂ 2).interior M) := by
      rw [(c i).coordinates_image_source_interior (hc i)]; exact hw.1
    obtain ⟨y, -, rfl⟩ := hw'
    exact mem_range_self _
  have : (𝓝[D ∩ W] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzDW
  refine ge_of_tendsto (hg.mono hDr) (eventually_nhdsWithin_of_forall fun w hw => ?_)
  obtain ⟨hwD, hwW⟩ := hw
  have hwD' : w ∈ (c i).coordinates '' ((c i).source ∩ (𝓡∂ 2).interior M) := by
    rw [(c i).coordinates_image_source_interior (hc i)]; exact hwD
  obtain ⟨y, ⟨hy, hyint⟩, rfl⟩ := hwD'
  have hyc : y ∈ (c i).chart.source := (c i).source_subset hy
  have hΦy : Φ y ∈ (c j).source := by
    have h : Φ ((c i).coordinates.symm ((c i).coordinates y)) ∈ (c j).source := hwW
    rwa [(c i).chart.extend_left_inv hyc] at h
  change 0 ≤ (surfaceMapJacobianWithin c Φ i j y).det
  rw [surfaceMapJacobianWithin_eq hc _ hyc hyint]
  exact (hor i j y hy hΦy hyint).le

/-- **Positivity half of `PulledCoeffRegular`.** -/
theorem pulledCoeff_posDef (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ) (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    (hor : SurfaceOrientationPreserving c Φ) (C : SurfaceConductivityDensity c)
    {i : ι} {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (c i).coordinateClosure) :
    (pulledCoeff hcover Φ C i q).PosDef := by
  obtain ⟨x, hx, rfl⟩ := hq
  have hxc : x ∈ (c i).chart.source := (c i).compact_closure_source.2 hx
  have hsx : (c i).coordinates.symm ((c i).coordinates x) = x := (c i).chart.extend_left_inv hxc
  have hk := pulledChart_mem hcover (Φ x)
  unfold pulledCoeff
  rw [hsx]
  exact densityPull_posDef (surfaceMapJacobianWithin_det_pos hc Φ hor hx hk)
    (C.posDef _ _ (mem_image_of_mem _ (subset_closure hk)))

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem continuous_euclideanJacobian :
    Continuous fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
      euclideanJacobian A := by
  refine continuous_pi fun m => continuous_pi fun l => ?_
  simp only [euclideanJacobian_apply]
  exact (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.basisFun (Fin 2) ℝ l)).continuous

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- `densityPull` is continuous at pairs with invertible Jacobian. -/
theorem continuousAt_densityPull {J A : Mat₂} (hJ : J.det ≠ 0) :
    ContinuousAt (fun p : Mat₂ × Mat₂ => densityPull p.1 p.2) (J, A) := by
  have hinv : ContinuousAt (fun p : Mat₂ × Mat₂ => p.1⁻¹) (J, A) :=
    (continuousAt_matrix_inv J (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hJ)).comp
      continuousAt_fst
  unfold densityPull
  exact (continuous_fst.matrix_det.continuousAt).smul
    ((hinv.mul continuousAt_snd).mul
      ((continuous_id.matrix_transpose.continuousAt).comp hinv))

omit [T2Space M] in
theorem domain_subset_range (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) (i : ι) :
    ((c i).domain : Set (EuclideanSpace ℝ (Fin 2))) ⊆ range (𝓡∂ 2) := by
  intro w hw
  have hw' : w ∈ (c i).coordinates '' ((c i).source ∩ (𝓡∂ 2).interior M) := by
    rw [(c i).coordinates_image_source_interior (hc i)]; exact hw
  obtain ⟨y, -, rfl⟩ := hw'
  exact mem_range_self _

theorem mem_closure_domain_inter (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {i : ι} {x : M} (hx : x ∈ closure (c i).source) {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hW : W ∈ 𝓝 ((c i).coordinates x)) :
    (c i).coordinates x ∈ closure (((c i).domain : Set (EuclideanSpace ℝ (Fin 2))) ∩ W) := by
  have hzD : (c i).coordinates x ∈ closure ((c i).domain : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← (c i).coordinateClosure_eq_closure_domain (hc i)]
    exact mem_image_of_mem _ hx
  rw [mem_closure_iff_nhds] at hzD ⊢
  intro t ht
  obtain ⟨w, hwt, hwD⟩ := hzD (t ∩ W) (inter_mem ht hW)
  exact ⟨w, hwt.1, hwD, hwt.2⟩

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem preimage_source_mem_nhds (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) {i j : ι} {x : M}
    (hxc : x ∈ (c i).chart.source) (hΦx : Φ x ∈ (c j).source) :
    {w | Φ ((c i).coordinates.symm w) ∈ (c j).source} ∈ 𝓝 ((c i).coordinates x) := by
  have hcont : ContinuousAt (Φ ∘ (c i).coordinates.symm) ((c i).coordinates x) :=
    Φ.continuous.continuousAt.comp ((c i).chart.continuousAt_extend_symm hxc)
  have hval : (Φ ∘ (c i).coordinates.symm) ((c i).coordinates x) = Φ x := by
    simp only [Function.comp_apply]
    rw [(c i).chart.extend_left_inv hxc]
  have h : (c j).source ∈ 𝓝 ((Φ ∘ (c i).coordinates.symm) ((c i).coordinates x)) := by
    rw [hval]; exact (c j).isOpen_source.mem_nhds hΦx
  exact hcont.preimage_mem_nhds h

/-- The pulled-back reading through a fixed target chart `j`. -/
def pullReading (c : ι → RelativelyCompactSurfaceChart M) (Φ : M → M)
    (C : SurfaceConductivityDensity c) (i j : ι) (w : EuclideanSpace ℝ (Fin 2)) : Mat₂ :=
  densityPull (euclideanJacobian (fderivWithin ℝ ((c j).coordinates ∘ Φ ∘ (c i).coordinates.symm)
      (range (𝓡∂ 2)) w))
    (C.coeff j (((c j).coordinates ∘ Φ ∘ (c i).coordinates.symm) w))

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem pullReading_coordinates (Φ : M → M) (C : SurfaceConductivityDensity c) {i j : ι} {x : M}
    (hxc : x ∈ (c i).chart.source) :
    pullReading c Φ C i j ((c i).coordinates x) =
      densityPull (surfaceMapJacobianWithin c Φ i j x) (C.coeff j ((c j).coordinates (Φ x))) := by
  unfold pullReading surfaceMapJacobianWithin
  simp only [Function.comp_apply]
  rw [(c i).chart.extend_left_inv hxc]

omit [T2Space M] in
theorem continuousWithinAt_pullReading
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) (C : SurfaceConductivityDensity c)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) {i j : ι} {x : M}
    (hxc : x ∈ (c i).chart.source) (hΦx : Φ x ∈ (c j).source) :
    ContinuousWithinAt (pullReading c Φ C i j)
      (range (𝓡∂ 2) ∩ {w | Φ ((c i).coordinates.symm w) ∈ (c j).source})
      ((c i).coordinates x) := by
  have hΦxc : Φ x ∈ (c j).chart.source := (c j).source_subset hΦx
  let F := (c j).coordinates ∘ Φ ∘ (c i).coordinates.symm
  set z := (c i).coordinates x with hz
  have hzr : z ∈ range (𝓡∂ 2) := mem_range_self _
  have hF : ContDiffWithinAt ℝ ∞ F (range (𝓡∂ 2)) z :=
    ((contMDiffAt_iff_chartReading (hc i) (hc j) hxc hΦxc).1 (Φ.contMDiff x)).2
  have hFz : F z = (c j).coordinates (Φ x) := by
    simp only [F, z, Function.comp_apply]
    rw [(c i).chart.extend_left_inv hxc]
  have hJ : ContinuousWithinAt (fun w => euclideanJacobian (fderivWithin ℝ F (range (𝓡∂ 2)) w))
      (range (𝓡∂ 2)) z :=
    continuous_euclideanJacobian.continuousAt.comp_continuousWithinAt
      ((hF.fderivWithin_right (m := 0) (𝓡∂ 2).uniqueDiffOn (by simp) hzr).continuousWithinAt)
  have hFzc : F z ∈ (c j).coordinateClosure := by
    rw [hFz]; exact mem_image_of_mem _ (subset_closure hΦx)
  have hA : ContinuousWithinAt (fun w => C.coeff j (F w))
      (range (𝓡∂ 2) ∩ {w | Φ ((c i).coordinates.symm w) ∈ (c j).source}) z :=
    (C.continuousOn j (F z) hFzc).comp (hF.continuousWithinAt.mono inter_subset_left)
      (fun w hw => mem_image_of_mem _ (subset_closure hw.2))
  have hdet : (euclideanJacobian (fderivWithin ℝ F (range (𝓡∂ 2)) z)).det ≠ 0 :=
    surfaceMapJacobianWithin_det_ne_zero hc Φ hxc hΦxc
  exact ContinuousAt.comp_continuousWithinAt (g := fun p : Mat₂ × Mat₂ => densityPull p.1 p.2)
    (f := fun w => (euclideanJacobian (fderivWithin ℝ F (range (𝓡∂ 2)) w), C.coeff j (F w)))
    (continuousAt_densityPull hdet) ((hJ.mono inter_subset_left).prodMk hA)

/-- **Chart independence up to the boundary.** On the closure of the trimmed source the
pulled-back coefficients may be read through any trimmed chart containing `Φ x`. -/
theorem densityPull_chart_independent_closure
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) (C : SurfaceConductivityDensity c)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hor : SurfaceOrientationPreserving c Φ) {i j k : ι} {x : M}
    (hx : x ∈ closure (c i).source) (hj : Φ x ∈ (c j).source) (hk : Φ x ∈ (c k).source) :
    densityPull (surfaceMapJacobianWithin c Φ i k x) (C.coeff k ((c k).coordinates (Φ x))) =
      densityPull (surfaceMapJacobianWithin c Φ i j x) (C.coeff j ((c j).coordinates (Φ x))) := by
  have hxc : x ∈ (c i).chart.source := (c i).compact_closure_source.2 hx
  rw [← pullReading_coordinates Φ C hxc, ← pullReading_coordinates Φ C hxc]
  set z := (c i).coordinates x
  let Wj := {w | Φ ((c i).coordinates.symm w) ∈ (c j).source}
  let Wk := {w | Φ ((c i).coordinates.symm w) ∈ (c k).source}
  let S := ((c i).domain : Set (EuclideanSpace ℝ (Fin 2))) ∩ (Wj ∩ Wk)
  have hzS : z ∈ closure S := mem_closure_domain_inter hc hx
    (inter_mem (preimage_source_mem_nhds Φ hxc hj) (preimage_source_mem_nhds Φ hxc hk))
  have : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzS
  have hSj : S ⊆ range (𝓡∂ 2) ∩ Wj := fun w hw => ⟨domain_subset_range hc i hw.1, hw.2.1⟩
  have hSk : S ⊆ range (𝓡∂ 2) ∩ Wk := fun w hw => ⟨domain_subset_range hc i hw.1, hw.2.2⟩
  have h₁ := ((continuousWithinAt_pullReading hc C Φ hxc hk).mono hSk).tendsto
  have h₂ := ((continuousWithinAt_pullReading hc C Φ hxc hj).mono hSj).tendsto
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with w hw
  obtain ⟨hwD, hwj, hwk⟩ := hw
  have hwD' : w ∈ (c i).coordinates '' ((c i).source ∩ (𝓡∂ 2).interior M) := by
    rw [(c i).coordinates_image_source_interior (hc i)]; exact hwD
  obtain ⟨y, ⟨hy, hyint⟩, rfl⟩ := hwD'
  have hyc : y ∈ (c i).chart.source := (c i).source_subset hy
  have hsy : (c i).coordinates.symm ((c i).coordinates y) = y := (c i).chart.extend_left_inv hyc
  have hΦj : Φ y ∈ (c j).source := by
    have h : Φ ((c i).coordinates.symm ((c i).coordinates y)) ∈ (c j).source := hwj
    rwa [hsy] at h
  have hΦk : Φ y ∈ (c k).source := by
    have h : Φ ((c i).coordinates.symm ((c i).coordinates y)) ∈ (c k).source := hwk
    rwa [hsy] at h
  have hΦint : Φ y ∈ (𝓡∂ 2).interior M := by
    have hI : Φ.toHomeomorph ⁻¹' (𝓡∂ 2).interior M = (𝓡∂ 2).interior M :=
      Φ.preimage_interior (by decide : (∞ : ℕ∞ω) ≠ 0)
    change y ∈ Φ.toHomeomorph ⁻¹' (𝓡∂ 2).interior M
    rw [hI]; exact hyint
  rw [pullReading_coordinates Φ C hyc, pullReading_coordinates Φ C hyc,
    surfaceMapJacobianWithin_eq hc _ hyc hyint, surfaceMapJacobianWithin_eq hc _ hyc hyint]
  exact (densityPull_chart_independent hc C (Φ.contMDiff.of_le (by exact_mod_cast le_top)) hor
    hy hΦj hΦk hyint hΦint).symm

section EntrySmooth

/-- Entrywise smoothness of a matrix-valued map within `s` at `q`. -/
def EntrySmoothAt (g : EuclideanSpace ℝ (Fin 2) → Mat₂) (s : Set (EuclideanSpace ℝ (Fin 2)))
    (q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ m l, ContDiffWithinAt ℝ ∞ (fun w => g w m l) s q

variable {g h : EuclideanSpace ℝ (Fin 2) → Mat₂} {s : Set (EuclideanSpace ℝ (Fin 2))}
  {q : EuclideanSpace ℝ (Fin 2)}

theorem EntrySmoothAt.mul (hg : EntrySmoothAt g s q) (hh : EntrySmoothAt h s q) :
    EntrySmoothAt (fun w => g w * h w) s q := by
  intro m l
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hg m 0).mul (hh 0 l)).add ((hg m 1).mul (hh 1 l))

theorem EntrySmoothAt.transpose (hg : EntrySmoothAt g s q) :
    EntrySmoothAt (fun w => (g w)ᵀ) s q := by
  intro m l
  simp only [Matrix.transpose_apply]
  exact hg l m

theorem EntrySmoothAt.smul {a : EuclideanSpace ℝ (Fin 2) → ℝ} (ha : ContDiffWithinAt ℝ ∞ a s q)
    (hg : EntrySmoothAt g s q) : EntrySmoothAt (fun w => a w • g w) s q := by
  intro m l
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact ha.mul (hg m l)

theorem EntrySmoothAt.det (hg : EntrySmoothAt g s q) :
    ContDiffWithinAt ℝ ∞ (fun w => (g w).det) s q := by
  simp only [Matrix.det_fin_two]
  exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))

theorem EntrySmoothAt.inv (hg : EntrySmoothAt g s q) (hd : (g q).det ≠ 0) :
    EntrySmoothAt (fun w => (g w)⁻¹) s q := by
  have e : (fun w => (g w)⁻¹) = fun w => (g w).det⁻¹ • (g w).adjugate := by
    funext w; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  refine EntrySmoothAt.smul (hg.det.inv hd) ?_
  intro m l
  simp only [Matrix.adjugate_fin_two]
  fin_cases m <;> fin_cases l <;> simp
  · exact hg 1 1
  · exact (hg 0 1).neg
  · exact (hg 1 0).neg
  · exact hg 0 0

theorem EntrySmoothAt.densityPull {J A : EuclideanSpace ℝ (Fin 2) → Mat₂}
    (hJ : EntrySmoothAt J s q) (hA : EntrySmoothAt A s q) (hd : (J q).det ≠ 0) :
    EntrySmoothAt (fun w => PLaplaceGenus.densityPull (J w) (A w)) s q := by
  unfold PLaplaceGenus.densityPull
  exact EntrySmoothAt.smul hJ.det (((hJ.inv hd).mul hA).mul (hJ.inv hd).transpose)

theorem EntrySmoothAt.mono {t : Set (EuclideanSpace ℝ (Fin 2))} (hg : EntrySmoothAt g s q)
    (hts : t ⊆ s) : EntrySmoothAt g t q :=
  fun m l => (hg m l).mono hts

end EntrySmooth

omit [T2Space M] in
/-- The pulled-back reading through a fixed chart is entrywise smooth up to the boundary. -/
theorem entrySmoothAt_pullReading
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) (C : SurfaceConductivityDensity c)
    (hC : C.IsSmooth c) (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) {i j : ι} {x : M}
    (hxc : x ∈ (c i).chart.source) (hΦx : Φ x ∈ (c j).source) :
    EntrySmoothAt (pullReading c Φ C i j)
      (range (𝓡∂ 2) ∩ {w | Φ ((c i).coordinates.symm w) ∈ (c j).source})
      ((c i).coordinates x) := by
  have hΦxc : Φ x ∈ (c j).chart.source := (c j).source_subset hΦx
  let F := (c j).coordinates ∘ Φ ∘ (c i).coordinates.symm
  set z := (c i).coordinates x with hz
  have hzr : z ∈ range (𝓡∂ 2) := mem_range_self _
  have hF : ContDiffWithinAt ℝ ∞ F (range (𝓡∂ 2)) z :=
    ((contMDiffAt_iff_chartReading (hc i) (hc j) hxc hΦxc).1 (Φ.contMDiff x)).2
  have hFz : F z = (c j).coordinates (Φ x) := by
    simp only [F, z, Function.comp_apply]
    rw [(c i).chart.extend_left_inv hxc]
  have hd : ContDiffWithinAt ℝ ∞ (fderivWithin ℝ F (range (𝓡∂ 2))) (range (𝓡∂ 2)) z :=
    hF.fderivWithin_right (𝓡∂ 2).uniqueDiffOn (by simp) hzr
  have hJ : EntrySmoothAt (fun w => euclideanJacobian (fderivWithin ℝ F (range (𝓡∂ 2)) w))
      (range (𝓡∂ 2)) z := by
    intro m l
    let L : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace.basisFun (Fin 2) ℝ l))
    refine (L.contDiff.comp_contDiffWithinAt hd).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_) ?_
    · simp only [euclideanJacobian_apply]; rfl
    · simp only [euclideanJacobian_apply]; rfl
  have hFzc : F z ∈ (c j).coordinateClosure := by
    rw [hFz]; exact mem_image_of_mem _ (subset_closure hΦx)
  have hA : EntrySmoothAt (fun w => C.coeff j (F w))
      (range (𝓡∂ 2) ∩ {w | Φ ((c i).coordinates.symm w) ∈ (c j).source}) z := by
    intro m l
    exact ContDiffWithinAt.comp (g := fun y => C.coeff j y m l) z (hC j m l (F z) hFzc)
      (hF.mono inter_subset_left) (fun w hw => mem_image_of_mem _ (subset_closure hw.2))
  have hdet : (euclideanJacobian (fderivWithin ℝ F (range (𝓡∂ 2)) z)).det ≠ 0 :=
    surfaceMapJacobianWithin_det_ne_zero hc Φ hxc hΦxc
  exact (hJ.mono inter_subset_left).densityPull hA hdet

/-- On the closed core, `pulledCoeff` agrees with the reading through any trimmed chart
containing the image point. -/
theorem pulledCoeff_eq_pullReading (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ) (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    (hor : SurfaceOrientationPreserving c Φ) (C : SurfaceConductivityDensity c)
    {i j : ι} {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (c i).coordinateClosure)
    (hj : Φ ((c i).coordinates.symm q) ∈ (c j).source) :
    pulledCoeff hcover Φ C i q = pullReading c Φ C i j q := by
  obtain ⟨x, hx, rfl⟩ := hq
  have hxc : x ∈ (c i).chart.source := (c i).compact_closure_source.2 hx
  have hsx : (c i).coordinates.symm ((c i).coordinates x) = x := (c i).chart.extend_left_inv hxc
  rw [hsx] at hj
  have hk := pulledChart_mem hcover (Φ x)
  unfold pulledCoeff
  rw [hsx, pullReading_coordinates Φ C hxc]
  exact densityPull_chart_independent_closure hc C Φ hor hx hj hk

/-- **Smoothness half of `PulledCoeffRegular`.** -/
theorem pulledCoeff_contDiffOn (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ) (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    (hor : SurfaceOrientationPreserving c Φ) (C : SurfaceConductivityDensity c)
    (hC : C.IsSmooth c) (i : ι) (k l : Fin 2) :
    ContDiffOn ℝ ∞ (fun q => pulledCoeff hcover Φ C i q k l) (c i).coordinateClosure := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := hq
  have hxc : x ∈ (c i).chart.source := (c i).compact_closure_source.2 hx
  set j := pulledChart hcover (Φ x)
  have hj : Φ x ∈ (c j).source := pulledChart_mem hcover (Φ x)
  have hW := preimage_source_mem_nhds Φ hxc hj
  have hsub : (c i).coordinateClosure ⊆ range (𝓡∂ 2) := by
    rintro _ ⟨y, -, rfl⟩; exact mem_range_self _
  have hR := (entrySmoothAt_pullReading hc C hC Φ hxc hj k l).mono
    (inter_subset_inter_left _ hsub)
  rw [contDiffWithinAt_inter hW] at hR
  refine hR.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hW] with w hw hwW
    rw [pulledCoeff_eq_pullReading hc hcover Φ hor C hw hwW]
  · have hsx : (c i).coordinates.symm ((c i).coordinates x) = x :=
      (c i).chart.extend_left_inv hxc
    have hj' : Φ ((c i).coordinates.symm ((c i).coordinates x)) ∈ (c j).source := by
      rw [hsx]; exact hj
    rw [pulledCoeff_eq_pullReading hc hcover Φ hor C (mem_image_of_mem _ hx) hj']

/-- **`PulledCoeffRegular` holds.** -/
theorem pulledCoeffRegular : PulledCoeffRegular c := by
  intro hc _ hcover Φ hor C hC i
  exact ⟨fun q hq => pulledCoeff_posDef hc hcover Φ hor C hq,
    pulledCoeff_contDiffOn hc hcover Φ hor C hC i⟩

/-- **The corrected bridge premise holds.** -/
theorem orientedPulledBackDensityPremise : OrientedPulledBackDensityPremise c :=
  orientedPulledBackDensityPremise_of_regular pulledCoeffRegular

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceMapJacobianWithin_det_ne_zero
#print axioms PLaplaceGenus.surfaceMapJacobianWithin_det_pos
#print axioms PLaplaceGenus.pulledCoeff_posDef
#print axioms PLaplaceGenus.densityPull_chart_independent_closure
#print axioms PLaplaceGenus.pulledCoeff_contDiffOn
#print axioms PLaplaceGenus.pulledCoeffRegular
#print axioms PLaplaceGenus.orientedPulledBackDensityPremise
