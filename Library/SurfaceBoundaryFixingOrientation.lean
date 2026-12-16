import SurfacePulledCoeffRegular

/-!
# Boundary-fixing diffeomorphisms have positive one-sided chart Jacobian

Lift of `TauCeti.boundaryFixing_det_pos_of_eventually` to the chart setting. The planar
lemma is reproduced verbatim as a private theorem, since `BoundaryFixingOrientation`
(importing all of `Mathlib`) cannot be imported alongside the shadowed supplement modules.
-/

open Set Filter Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

section Planar

omit [TopologicalSpace M] in
private theorem planar_boundaryFixing_det_pos_of_eventually
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (hp : p 0 = 0)
    (hF : HasFDerivWithinAt F L {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} p)
    (hface : ∀ᶠ x in 𝓝 p, x 0 = 0 → F x = x)
    (hmaps : MapsTo F {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} {x | 0 ≤ x 0})
    (hdet : LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  set H : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0} with hH
  set e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with he0
  set e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he1
  -- derivative along the face
  have hL1 : L e1 = e1 := by
    have hline : HasDerivAt (fun t : ℝ => p + t • e1) e1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add p
    have hF' : HasFDerivWithinAt F L H ((fun t : ℝ => p + t • e1) 0) := by simpa using hF
    have hcomp := hF'.comp_hasDerivWithinAt (s := univ) (x := (0 : ℝ)) hline.hasDerivWithinAt
      (by
        intro t _
        simp [hH, he1, hp])
    rw [hasDerivWithinAt_univ] at hcomp
    have hcont : Tendsto (fun t : ℝ => p + t • e1) (𝓝 0) (𝓝 p) := by
      simpa using hline.continuousAt.tendsto
    have heq : (F ∘ fun t : ℝ => p + t • e1) =ᶠ[𝓝 0] fun t : ℝ => p + t • e1 := by
      filter_upwards [hcont.eventually hface] with t ht
      exact ht (by simp [he1, hp])
    exact (hcomp.congr_of_eventuallyEq heq.symm).unique hline
  -- normal component nonnegative
  have hL0 : 0 ≤ (L e0) 0 := by
    have hline : HasDerivAt (fun t : ℝ => p + t • e0) e0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add p
    have hF' : HasFDerivWithinAt F L H ((fun t : ℝ => p + t • e0) 0) := by simpa using hF
    have hcomp := hF'.comp_hasDerivWithinAt (s := Ici 0) (x := (0 : ℝ))
      hline.hasDerivWithinAt
      (by
        intro t ht
        simp [hH, he0, hp]
        exact ht)
    have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt
      (x := (0 : ℝ)) hcomp
    have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
      ext t
      simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
      constructor
      · intro h
        exact lt_of_le_of_ne h.1 (Ne.symm h.2)
      · intro h
        exact ⟨h.le, h.ne'⟩
    rw [hasDerivWithinAt_iff_tendsto_slope, hset] at hcoord
    refine ge_of_tendsto hcoord ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hval : 0 ≤ (F (p + t • e0)) 0 := hmaps (by simp [hH, he0, hp]; exact ht0.le)
    have hFp : F p = p := hface.self_of_nhds hp
    rw [slope_def_field]
    show 0 ≤ ((F (p + t • e0)) 0 - (F (p + (0 : ℝ) • e0)) 0) / (t - 0)
    rw [zero_smul, add_zero, hFp, hp, sub_zero, sub_zero]
    exact div_nonneg hval ht0.le
  -- determinant computation
  have hdet_eq : LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      = (L e0) 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
    rw [← he0, ← he1, hL1]
    simp [he1]
  rw [hdet_eq] at hdet ⊢
  exact lt_of_le_of_ne hL0 (Ne.symm hdet)

end Planar

omit [T2Space M] in
theorem surfaceMapJacobianWithin_det_pos_of_boundaryFixing
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) {i : ι} {x : M}
    (hb : x ∈ (𝓡∂ 2).boundary M) (hx : x ∈ (c i).chart.source) :
    0 < (surfaceMapJacobianWithin c Φ i i x).det := by
  let F := (c i).coordinates ∘ Φ ∘ (c i).coordinates.symm
  set q := (c i).coordinates x with hq
  have hΦx : Φ x ∈ (c i).chart.source := by rw [hfix x hb]; exact hx
  have hrange : range (𝓡∂ 2) = {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace 2
  have hq0 : q 0 = 0 := by
    have := (surfaceBoundaryPoint_iff_chart_zero (hc i) hx).1 hb
    exact this
  have hF : ContDiffWithinAt ℝ ∞ F (range (𝓡∂ 2)) q :=
    ((contMDiffAt_iff_chartReading (hc i) (hc i) hx hΦx).1 (Φ.contMDiff x)).2
  have hFd := (hF.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hmaps : MapsTo F {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} {y | 0 ≤ y 0} := by
    intro w _
    rw [← hrange]
    change (𝓡∂ 2) ((c i).chart _) ∈ range (𝓡∂ 2)
    exact mem_range_self _
  have hface : ∀ᶠ w in 𝓝 q, w 0 = 0 → F w = w := by
    have ht := (c i).chart.extend_target_mem_nhdsWithin (I := 𝓡∂ 2) hx
    rw [mem_nhdsWithin] at ht
    obtain ⟨U, hUo, hqU, hUt⟩ := ht
    filter_upwards [hUo.mem_nhds hqU] with w hwU hw0
    have hwr : w ∈ range (𝓡∂ 2) := by rw [hrange]; exact le_of_eq hw0.symm
    have hwt : w ∈ (c i).coordinates.target := hUt ⟨hwU, hwr⟩
    set y := (c i).coordinates.symm w with hy
    have hys : y ∈ (c i).chart.source := by
      have := (c i).coordinates.map_target hwt
      rw [OpenPartialHomeomorph.extend_source] at this
      exact this
    have hyw : (c i).coordinates y = w := (c i).coordinates.right_inv hwt
    have hyb : y ∈ (𝓡∂ 2).boundary M := by
      apply (surfaceBoundaryPoint_iff_chart_zero (hc i) hys).2
      have : ((c i).coordinates y) 0 = 0 := by rw [hyw]; exact hw0
      exact this
    change (c i).coordinates (Φ y) = w
    rw [hfix y hyb, hyw]
  have hne := surfaceMapJacobianWithin_det_ne_zero hc Φ hx hΦx
  have hdetEq : (surfaceMapJacobianWithin c Φ i i x).det =
      LinearMap.det ((fderivWithin ℝ F (range (𝓡∂ 2)) q :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    unfold surfaceMapJacobianWithin euclideanJacobian
    exact LinearMap.det_toMatrix _ _
  rw [hdetEq] at hne ⊢
  have hFd' : HasFDerivWithinAt F (fderivWithin ℝ F (range (𝓡∂ 2)) q)
      {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} q := by
    rw [← hrange]; exact hFd
  exact planar_boundaryFixing_det_pos_of_eventually F _ q hq0 hFd' hface hmaps hne

omit [T2Space M] in
/-- The same on the trimmed chart source. -/
theorem surfaceMapJacobianWithin_det_pos_of_boundaryFixing'
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) {i : ι} {x : M}
    (hb : x ∈ (𝓡∂ 2).boundary M) (hx : x ∈ (c i).source) :
    0 < (surfaceMapJacobianWithin c Φ i i x).det :=
  surfaceMapJacobianWithin_det_pos_of_boundaryFixing hc Φ hfix hb ((c i).source_subset hx)

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceMapJacobianWithin_det_pos_of_boundaryFixing
#print axioms PLaplaceGenus.surfaceMapJacobianWithin_det_pos_of_boundaryFixing'
