import IntrinsicSurfaceMetric

open Set Bundle Matrix
open scoped Manifold ContDiff Matrix

namespace PLaplaceGenus
noncomputable section

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The pullback of the manifold derivative by the inverse chart derivative.
This uses the half-space derivative also at boundary points. -/
def surfaceChartDifferential (f : M → ℝ) (c : RelativelyCompactSurfaceChart M)
    (q : SurfacePlane) : SurfacePlane →L[ℝ] ℝ :=
  let y := (𝓡∂ 2).symm q
  (mfderiv (𝓡∂ 2) (𝓘(ℝ, ℝ)) f (c.chart.symm y)).comp
    (intrinsicInverseChartDeriv c y)

/-- The coordinate components of the pulled-back covector. -/
def surfaceChartCovector (f : M → ℝ) (c : RelativelyCompactSurfaceChart M)
    (q : SurfacePlane) : Fin 2 → ℝ :=
  fun i => surfaceChartDifferential f c q (EuclideanSpace.basisFun (Fin 2) ℝ i)

set_option backward.isDefEq.respectTransparency false in
theorem surfaceChartCovector_continuousOn [T2Space M]
    (f : M → ℝ) (hf : ContMDiff (𝓡∂ 2) (𝓘(ℝ, ℝ)) ∞ f)
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) :
    ContinuousOn (surfaceChartCovector f c) c.coordinateClosure := by
  have htarget : MapsTo (𝓡∂ 2).symm c.coordinateClosure c.chart.target := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := c.compact_closure_source.2 hx
    have ht := c.coordinates.map_source (show x ∈ c.coordinates.source by
      simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source]
        using hx')
    exact ((c.chart.extend_target (I := 𝓡∂ 2)) ▸ ht).1
  let T := TangentBundle (𝓘(ℝ, ℝ)) ℝ
  let snd : T → ℝ := fun p => p.2
  have hsnd : Continuous snd := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have h := (FiberBundle.continuousAt_totalSpace ℝ (id : T → T)
      (x₀ := p)).1 continuousAt_id
    have heq : (fun q : T =>
        (trivializationAt ℝ (TangentSpace (𝓘(ℝ, ℝ))) p.proj q).2) = snd := by
      funext q
      exact congrArg Prod.snd (trivializationAt_model_space_apply q p.proj)
    rw [← heq]
    exact h.2
  let tf : TangentBundle (𝓡∂ 2) M → T := tangentMap (𝓡∂ 2) (𝓘(ℝ, ℝ)) f
  have htf : Continuous tf := hf.continuous_tangentMap (by decide)
  apply continuousOn_pi.mpr
  intro i
  let w : SurfacePlane := EuclideanSpace.basisFun (Fin 2) ℝ i
  let v (y : EuclideanHalfSpace 2) : TangentBundle (𝓡∂ 2) M :=
    ⟨c.chart.symm y, intrinsicInverseChartDeriv c y w⟩
  have hv : ContinuousOn v c.chart.target := intrinsicInverseChartDeriv_continuousOn c hc w
  have hsymm : ContinuousOn (𝓡∂ 2).symm c.coordinateClosure := (𝓡∂ 2).continuousOn_symm
  have hlocal : ContinuousOn (v ∘ (𝓡∂ 2).symm) c.coordinateClosure :=
    hv.comp hsymm htarget
  change ContinuousOn ((snd ∘ tf) ∘ (v ∘ (𝓡∂ 2).symm)) c.coordinateClosure
  exact (hsnd.comp htf).comp_continuousOn hlocal

theorem surfaceChartCovector_ne_zero [T2Space M]
    (f : M → ℝ)
    (hf : ∀ x, mfderiv (𝓡∂ 2) (𝓘(ℝ, ℝ)) f x ≠ 0)
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {q : SurfacePlane} (hq : q ∈ c.coordinateClosure) :
    surfaceChartCovector f c q ≠ 0 := by
  have htarget : (𝓡∂ 2).symm q ∈ c.chart.target := by
    obtain ⟨x, hx, rfl⟩ := hq
    have hx' := c.compact_closure_source.2 hx
    have ht := c.coordinates.map_source (show x ∈ c.coordinates.source by
      simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source]
        using hx')
    exact ((c.chart.extend_target (I := 𝓡∂ 2)) ▸ ht).1
  have hs : Function.Surjective (intrinsicInverseChartDeriv c ((𝓡∂ 2).symm q)) :=
    (mdifferentiable_of_mem_atlas (I := 𝓡∂ 2) hc).symm.mfderiv_surjective htarget
  intro hzero
  have hD : surfaceChartDifferential f c q = 0 := by
    have heq : (surfaceChartDifferential f c q).toLinearMap = (0 : SurfacePlane →ₗ[ℝ] ℝ) := by
      apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
      intro i
      exact congrFun hzero i
    apply ContinuousLinearMap.ext
    exact LinearMap.congr_fun heq
  apply hf (c.chart.symm ((𝓡∂ 2).symm q))
  ext v
  obtain ⟨w, rfl⟩ := hs v
  exact congrFun (congrArg DFunLike.coe hD) w

set_option backward.isDefEq.respectTransparency false in
theorem surfaceChartDifferential_forward
    (f : M → ℝ) (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {p : M} (hp : p ∈ (c.source ∩ d.source) ∩ (𝓡∂ 2).interior M) :
    surfaceChartDifferential f c (c.coordinates p) =
      (surfaceChartDifferential f d (d.coordinates p)).comp
        (fderiv ℝ (c.coordinateChange d) (c.coordinates p)) := by
  have compute (a : RelativelyCompactSurfaceChart M)
      (ha : a.chart ∈ atlas (EuclideanHalfSpace 2) M) (hsrc : p ∈ a.source) :
      surfaceChartDifferential f a (a.coordinates p) =
        (mfderiv (𝓡∂ 2) (𝓘(ℝ, ℝ)) f p).comp
          (mfderiv (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) a.coordinates.symm (a.coordinates p)) := by
    unfold surfaceChartDifferential
    change (mfderiv (𝓡∂ 2) (𝓘(ℝ, ℝ)) f
      (a.chart.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (a.chart p))))).comp
      (intrinsicInverseChartDeriv a ((𝓡∂ 2).symm ((𝓡∂ 2) (a.chart p)))) = _
    rw [(𝓡∂ 2).left_inv,
      intrinsicInverseChartDeriv_eq_extended a ha (a.source_subset hsrc) hp.2,
      a.chart.left_inv (a.source_subset hsrc)]
  rw [compute c hc hp.1.1, compute d hd hp.1.2, extended_inverseChart_chain c d hc hd hp]
  rfl

private theorem ofLp_adjoint_one_eq (L : SurfacePlane →L[ℝ] ℝ) :
    WithLp.ofLp (L.adjoint 1) = fun i => L (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  funext i
  rw [← EuclideanSpace.inner_basisFun_real, ContinuousLinearMap.adjoint_inner_left]
  simp

theorem surfaceChartCovector_covariant
    (f : M → ℝ) (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {q : SurfacePlane} (hq : q ∈ c.overlapInterior d)
    (hJ : (euclideanJacobian (fderiv ℝ (c.coordinateChange d) q)).det ≠ 0) :
    let J := euclideanJacobian (fderiv ℝ (c.coordinateChange d) q)
    surfaceChartCovector f d (c.coordinateChange d q) =
      J⁻¹ᵀ *ᵥ surfaceChartCovector f c q := by
  obtain ⟨p, hp, rfl⟩ := hq
  dsimp only
  have hs : p ∈ c.coordinates.source := by
    simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source]
      using c.source_subset hp.1.1
  have hchange : c.coordinateChange d (c.coordinates p) = d.coordinates p := by
    change d.coordinates (c.coordinates.symm (c.coordinates p)) = _
    rw [c.coordinates.left_inv hs]
  rw [hchange]
  let A := fderiv ℝ (c.coordinateChange d) (c.coordinates p)
  let L := surfaceChartDifferential f d (d.coordinates p)
  have hforward : surfaceChartDifferential f c (c.coordinates p) = L.comp A :=
    surfaceChartDifferential_forward f c d hc hd hp
  have hvec := ofLp_eq_invTranspose_mulVec_adjoint A (L.adjoint 1) hJ
  change (fun i => L (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
    (euclideanJacobian A)⁻¹ᵀ *ᵥ
      (fun i => surfaceChartDifferential f c (c.coordinates p)
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
  rw [hforward, ← ofLp_adjoint_one_eq L, ← ofLp_adjoint_one_eq (L.comp A),
    ContinuousLinearMap.adjoint_comp]
  exact hvec

#print axioms surfaceChartCovector_continuousOn
#print axioms surfaceChartCovector_ne_zero
#print axioms surfaceChartDifferential_forward
#print axioms surfaceChartCovector_covariant

end
end PLaplaceGenus
