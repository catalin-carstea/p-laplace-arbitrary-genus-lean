import SurfaceCharts
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import SurfacePartition
import WeakGradientCoordinates
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.InnerProductSpace.GramMatrix

open Set Bundle Matrix
open scoped Manifold ContDiff

namespace PLaplaceGenus
noncomputable section
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

abbrev SurfacePlane := EuclideanSpace ℝ (Fin 2)
abbrev IntrinsicMetric (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] :=
  Bundle.ContinuousRiemannianMetric SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type _)

def intrinsicInverseChartDeriv
    (c : RelativelyCompactSurfaceChart M) (x : EuclideanHalfSpace 2) :
    SurfacePlane →L[ℝ] TangentSpace (𝓡∂ 2) (c.chart.symm x) :=
  mfderiv (𝓡∂ 2) (𝓡∂ 2) c.chart.symm x

def intrinsicChartMetric (g : IntrinsicMetric M)
    (c : RelativelyCompactSurfaceChart M) (x : EuclideanHalfSpace 2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => g.inner (c.chart.symm x)
    (intrinsicInverseChartDeriv c x (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (intrinsicInverseChartDeriv c x (EuclideanSpace.basisFun (Fin 2) ℝ j))

theorem intrinsicChartMetric_posDef (g : IntrinsicMetric M)
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {x : EuclideanHalfSpace 2} (hx : x ∈ c.chart.target) :
    (intrinsicChartMetric g c x).PosDef := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡∂ 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A := intrinsicInverseChartDeriv c x
  let v : Fin 2 → TangentSpace (𝓡∂ 2) (c.chart.symm x) :=
    fun i => A (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hA : Function.Injective A := (mdifferentiable_of_mem_atlas hc).symm.mfderiv_injective hx
  have hv : LinearIndependent ℝ v :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.map' A.toLinearMap
      (LinearMap.ker_eq_bot.mpr hA)
  change (Matrix.gram ℝ v).PosDef
  exact Matrix.posDef_gram_of_linearIndependent hv

theorem continuous_tangent_halfSpace_const (w : SurfacePlane) :
    Continuous (fun x : EuclideanHalfSpace 2 =>
      Bundle.TotalSpace.mk' SurfacePlane x (E := TangentSpace (𝓡∂ 2)) w) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  simpa only [trivializationAt_model_space_apply] using continuousAt_const

theorem intrinsicInverseChartDeriv_continuousOn
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) (w : SurfacePlane) :
    ContinuousOn (fun x : EuclideanHalfSpace 2 =>
      Bundle.TotalSpace.mk' SurfacePlane (c.chart.symm x) (intrinsicInverseChartDeriv c x w))
      c.chart.target := by
  have h := (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞)
    (IsManifold.subset_maximalAtlas hc)).continuousOn_tangentMapWithin
    (by decide) c.chart.open_target.uniqueMDiffOn
  have hc := h.comp (continuous_tangent_halfSpace_const w).continuousOn
    (fun _ hx => hx)
  refine hc.congr fun x hx => ?_
  congr 1
  exact congrArg (fun A : SurfacePlane →L[ℝ] TangentSpace (𝓡∂ 2) (c.chart.symm x) => A w)
    (mfderivWithin_of_mem_nhds (c.chart.open_target.mem_nhds hx)).symm

theorem intrinsicChartMetric_continuousOn (g : IntrinsicMetric M)
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) :
    ContinuousOn (intrinsicChartMetric g c) c.chart.target := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡∂ 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type _) :=
    inferInstanceAs (letI : Bundle.RiemannianBundle (TangentSpace (𝓡∂ 2) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsContinuousRiemannianBundle SurfacePlane
        (TangentSpace (𝓡∂ 2) : M → Type _))
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact (intrinsicInverseChartDeriv_continuousOn c hc _).inner_bundle
    (intrinsicInverseChartDeriv_continuousOn c hc _)

def intrinsicChartPlaneMetric (g : IntrinsicMetric M)
    (c : RelativelyCompactSurfaceChart M) (x : SurfacePlane) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  intrinsicChartMetric g c ((𝓡∂ 2).symm x)

theorem intrinsicChartPlaneMetric_continuous_posDef [T2Space M] (g : IntrinsicMetric M)
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) :
    ContinuousOn (intrinsicChartPlaneMetric g c) c.coordinateClosure ∧
      ∀ x ∈ c.coordinateClosure, (intrinsicChartPlaneMetric g c x).PosDef := by
  have h : MapsTo (𝓡∂ 2).symm c.coordinateClosure c.chart.target := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := c.compact_closure_source.2 hx
    have ht := c.coordinates.map_source (show x ∈ c.coordinates.source by simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source] using hx')
    exact ((c.chart.extend_target (I := 𝓡∂ 2)) ▸ ht).1
  exact ⟨(intrinsicChartMetric_continuousOn g c hc).comp
    (𝓡∂ 2).continuousOn_symm h, fun x hx => intrinsicChartMetric_posDef g c hc (h hx)⟩

theorem mfderiv_surfaceModel (x : EuclideanHalfSpace 2) :
    mfderiv (𝓡∂ 2) (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) x =
      ContinuousLinearMap.id ℝ SurfacePlane := by
  have hd := ((𝓡∂ 2).contMDiff (n := ∞) x).mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)
  apply HasMFDerivAt.mfderiv
  refine ⟨hd.continuousAt, ?_⟩
  have h : EqOn (writtenInExtChartAt (𝓡∂ 2) (𝓘(ℝ, SurfacePlane)) x (𝓡∂ 2)) id
      (range (𝓡∂ 2)) := by
    intro y hy
    change extChartAt (𝓘(ℝ, SurfacePlane)) ((𝓡∂ 2) x)
      ((𝓡∂ 2) ((extChartAt (𝓡∂ 2) x).symm y)) = y
    rw [extChartAt_model_space_eq_id]
    change (𝓡∂ 2) ((extChartAt (𝓡∂ 2) x).symm y) = y
    exact (extChartAt (𝓡∂ 2) x).right_inv (by simpa [extChartAt, chartAt_self_eq, mfld_simps] using hy)
  exact (hasFDerivAt_id _).hasFDerivWithinAt.congr h (h (mem_range_self x))

theorem mdifferentiableAt_surfaceInverseChart
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {p : M} (hsrc : p ∈ c.chart.source) (hint : p ∈ (𝓡∂ 2).interior M) :
    MDifferentiableAt (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) c.coordinates.symm (c.coordinates p) := by
  let I := 𝓡∂ 2
  have ht : c.coordinates p ∈ c.coordinates.target :=
    c.coordinates.map_source (by simpa [RelativelyCompactSurfaceChart.coordinates] using hsrc)
  have hi : c.coordinates p ∈ interior (range I) :=
    c.chart.interior_extend_target_subset_interior_range
      (((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) hc hsrc).mp hint)
  have hn : c.coordinates.target ∈ nhds (c.coordinates p) := by
    rw [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_target]
    exact Filter.inter_mem ((c.chart.open_target.preimage I.continuous_symm).mem_nhds
      ((c.chart.extend_target (I := I) ▸ ht).1)) (mem_interior_iff_mem_nhds.mp hi)
  have hsm := contMDiffOn_extend_symm (I := I) (n := ∞) (IsManifold.subset_maximalAtlas hc)
  rw [← c.chart.extend_target' (I := I)] at hsm
  exact ((hsm _ ht).contMDiffAt hn).mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)

set_option backward.isDefEq.respectTransparency false in
theorem intrinsicInverseChartDeriv_eq_extended
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {p : M} (hsrc : p ∈ c.chart.source) (hint : p ∈ (𝓡∂ 2).interior M) :
    intrinsicInverseChartDeriv c (c.chart p) =
      mfderiv (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) c.coordinates.symm (c.coordinates p) := by
  let I := 𝓡∂ 2
  have hdiff := mdifferentiableAt_surfaceInverseChart c hc hsrc hint
  have hI := ((I.contMDiff (n := ∞) (c.chart p))).mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)
  have heq : c.coordinates.symm ∘ I = c.chart.symm := by
    funext y
    change c.chart.symm (I.symm (I y)) = c.chart.symm y
    rw [I.left_inv]
  have hh := mfderiv_comp (c.chart p) hdiff hI
  rw [heq, mfderiv_surfaceModel] at hh
  exact hh.trans (by ext v; rfl)

set_option backward.isDefEq.respectTransparency false in
theorem extended_inverseChart_chain (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {p : M} (hp : p ∈ (c.source ∩ d.source) ∩ (𝓡∂ 2).interior M) :
    let D := fderiv ℝ (c.coordinateChange d) (c.coordinates p)
    mfderiv (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) c.coordinates.symm (c.coordinates p) =
      (mfderiv (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) d.coordinates.symm (d.coordinates p)) ∘L D := by
  let I := 𝓡∂ 2
  let H := 𝓘(ℝ, SurfacePlane)
  have hcs := c.source_subset hp.1.1
  have hds := d.source_subset hp.1.2
  have hp' : p ∈ c.coordinates.source := by
    simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source] using hcs
  have hq' : p ∈ d.coordinates.source := by
    simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source] using hds
  have heq : c.coordinateChange d (c.coordinates p) = d.coordinates p := by
    change d.coordinates (c.coordinates.symm (c.coordinates p)) = _
    rw [c.coordinates.left_inv hp']
  have hcd : MDifferentiableAt H H (c.coordinateChange d) (c.coordinates p) := by
    have h := (d.chart.contMDiffAt_extend (I := I) (n := ∞) (IsManifold.subset_maximalAtlas hd) hds)
    have h' : ContMDiffAt I H ∞ d.coordinates (c.coordinates.symm (c.coordinates p)) :=
      (c.coordinates.left_inv hp').symm ▸ h
    exact (h'.mdifferentiableAt (by decide)).comp _ (mdifferentiableAt_surfaceInverseChart c hc hcs hp.2)
  have hD : MDifferentiableAt H I d.coordinates.symm (c.coordinateChange d (c.coordinates p)) :=
    heq.symm ▸ mdifferentiableAt_surfaceInverseChart d hd hds hp.2
  have hEq : d.coordinates.symm ∘ (c.coordinateChange d) =ᶠ[nhds (c.coordinates p)] c.coordinates.symm := by
    filter_upwards [(c.isOpen_overlapInterior d hc).mem_nhds
        (mem_image_of_mem c.coordinates hp)] with x hx
    have hs := c.overlapInterior_subset_changeSource d hx
    exact d.coordinates.left_inv (show c.coordinates.symm x ∈ d.coordinates.source from hs.2)
  have h := mfderiv_comp (c.coordinates p) hD hcd
  rw [hEq.mfderiv_eq, mfderiv_eq_fderiv, heq] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem intrinsicChartPlaneMetric_toMatrix (g : IntrinsicMetric M)
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {p : M} (hsrc : p ∈ c.chart.source) (hint : p ∈ (𝓡∂ 2).interior M) :
    let D := mfderiv (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) c.coordinates.symm (c.coordinates p)
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    intrinsicChartPlaneMetric g c (c.coordinates p) =
      LinearMap.toMatrix₂ b b ((g.inner p).toBilinForm.comp D.toLinearMap D.toLinearMap) := by
  dsimp only
  apply Matrix.ext
  intro i j
  simp only [intrinsicChartPlaneMetric, intrinsicChartMetric, LinearMap.toMatrix₂_apply,
    LinearMap.BilinForm.comp_apply, ContinuousLinearMap.toBilinForm_apply]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ)
  let D := mfderiv (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) c.coordinates.symm (c.coordinates p)
  change g.inner (c.chart.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (c.chart p))))
    (intrinsicInverseChartDeriv c ((𝓡∂ 2).symm ((𝓡∂ 2) (c.chart p))) (b i))
    (intrinsicInverseChartDeriv c ((𝓡∂ 2).symm ((𝓡∂ 2) (c.chart p))) (b j)) =
      g.inner p (D (b i)) (D (b j))
  rw [(𝓡∂ 2).left_inv, intrinsicInverseChartDeriv_eq_extended c hc hsrc hint]
  exact congrArg (fun q : M => g.inner q (D (b i)) (D (b j))) (c.chart.left_inv hsrc)

set_option backward.isDefEq.respectTransparency false in
theorem intrinsicChartPlaneMetric_forward (g : IntrinsicMetric M)
    (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {p : M} (hp : p ∈ (c.source ∩ d.source) ∩ (𝓡∂ 2).interior M) :
    let J := euclideanJacobian (fderiv ℝ (c.coordinateChange d) (c.coordinates p))
    intrinsicChartPlaneMetric g c (c.coordinates p) =
      Jᵀ * intrinsicChartPlaneMetric g d (d.coordinates p) * J := by
  dsimp only
  rw [intrinsicChartPlaneMetric_toMatrix g c hc (c.source_subset hp.1.1) hp.2,
    intrinsicChartPlaneMetric_toMatrix g d hd (d.source_subset hp.1.2) hp.2,
    extended_inverseChart_chain c d hc hd hp]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let T := (mfderiv (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) d.coordinates.symm (d.coordinates p)).toLinearMap
  let D := (fderiv ℝ (c.coordinateChange d) (c.coordinates p)).toLinearMap
  have h := LinearMap.toMatrix₂_compl₁₂ b b b b
    ((g.inner p).toBilinForm.comp T T) D D
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem intrinsicChartPlaneMetric_covariant (g : IntrinsicMetric M)
    (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {x : SurfacePlane} (hx : x ∈ c.overlapInterior d) :
    let J := euclideanJacobian (fderiv ℝ (c.coordinateChange d) x)
    intrinsicChartPlaneMetric g d (c.coordinateChange d x) =
      J⁻¹ᵀ * intrinsicChartPlaneMetric g c x * J⁻¹ := by
  obtain ⟨p, hp, rfl⟩ := hx
  let D := fderiv ℝ (c.coordinateChange d) (c.coordinates p)
  let E := fderiv ℝ (d.coordinateChange c) (d.coordinates p)
  let J := euclideanJacobian D
  let K := euclideanJacobian E
  let A := mfderiv (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) c.coordinates.symm (c.coordinates p)
  let B := mfderiv (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) d.coordinates.symm (d.coordinates p)
  have hAc : A = B ∘L D := extended_inverseChart_chain c d hc hd hp
  have hBc : B = A ∘L E := extended_inverseChart_chain d c hd hc ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have hA : Function.Injective A := by
    have hsrc := c.source_subset hp.1.1
    have hi := intrinsicInverseChartDeriv_eq_extended c hc hsrc hp.2
    dsimp only [A]
    rw [← hi]
    exact (mdifferentiable_of_mem_atlas hc).symm.mfderiv_injective (c.chart.map_source hsrc)
  have hED : E ∘L D = ContinuousLinearMap.id ℝ SurfacePlane := by
    apply ContinuousLinearMap.ext
    intro v
    apply hA
    calc
      A (E (D v)) = B (D v) := (congrArg (fun L : SurfacePlane →L[ℝ] SurfacePlane => L (D v)) hBc).symm
      _ = A v := (congrArg (fun L : SurfacePlane →L[ℝ] SurfacePlane => L v) hAc).symm
  have hKJ : K * J = 1 := by
    change euclideanJacobian E * euclideanJacobian D = 1
    rw [euclideanJacobian, euclideanJacobian, ← LinearMap.toMatrix_comp]
    change euclideanJacobian (E ∘L D) = 1
    rw [hED]
    exact LinearMap.toMatrix_id _
  have hJ := J.mul_nonsing_inv (Matrix.isUnit_det_of_left_inverse hKJ)
  have heq : c.coordinateChange d (c.coordinates p) = d.coordinates p := by
    change d.coordinates (c.coordinates.symm (c.coordinates p)) = _
    rw [c.coordinates.left_inv]
    simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source]
      using c.source_subset hp.1.1
  change intrinsicChartPlaneMetric g d (c.coordinateChange d (c.coordinates p)) =
    J⁻¹ᵀ * intrinsicChartPlaneMetric g c (c.coordinates p) * J⁻¹
  rw [heq, intrinsicChartPlaneMetric_forward g c d hc hd hp]
  change intrinsicChartPlaneMetric g d (d.coordinates p) =
    J⁻¹ᵀ * (Jᵀ * intrinsicChartPlaneMetric g d (d.coordinates p) * J) * J⁻¹
  calc
    _ = (J * J⁻¹)ᵀ * intrinsicChartPlaneMetric g d (d.coordinates p) * (J * J⁻¹) := by
      rw [hJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]

#print axioms intrinsicChartPlaneMetric_continuous_posDef
#print axioms intrinsicChartPlaneMetric_covariant
end
end PLaplaceGenus
