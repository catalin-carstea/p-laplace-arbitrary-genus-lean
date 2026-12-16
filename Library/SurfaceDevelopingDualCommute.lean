import SurfaceDevelopingAffineMultiplier
import SurfaceDevelopingDualSmooth

noncomputable section

set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 185000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function Matrix
open scoped ContDiff Manifold Matrix Topology

namespace PLaplaceGenus

/-- Two vector fields sent to constant vectors by the derivative of a local
coordinate map commute. This uses only pointwise injectivity at the testing
point and does not require an injective developing map on the surface. -/
theorem inverseFrame_mixedFDeriv_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F V W : E → E} {u : E → ℝ} {x a b : E}
    (hF : ContDiffAt ℝ 2 F x) (hu : ContDiffAt ℝ 2 u x)
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)
    (hInjective : Injective (fderiv ℝ F x))
    (ha : (fun q => fderiv ℝ F q (V q)) =ᶠ[𝓝 x] fun _ => a)
    (hb : (fun q => fderiv ℝ F q (W q)) =ᶠ[𝓝 x] fun _ => b) :
    fderiv ℝ (fun q => fderiv ℝ u q (V q)) x (W x) =
      fderiv ℝ (fun q => fderiv ℝ u q (W q)) x (V x) := by
  have hDF := ((hF.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by decide)).differentiableAt
    (by decide)).hasFDerivAt
  have hDu := ((hu.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by decide)).differentiableAt
    (by decide)).hasFDerivAt
  have hProductV := (hDF.clm_apply hV.hasFDerivAt).fderiv
  have hProductW := (hDF.clm_apply hW.hasFDerivAt).fderiv
  have hConst (y : E) : fderiv ℝ (fun _ : E => y) x = 0 :=
    (hasFDerivAt_const y x).fderiv
  rw [ha.fderiv_eq, hConst] at hProductV
  rw [hb.fderiv_eq, hConst] at hProductW
  have hVa := DFunLike.congr_fun hProductV (W x)
  have hWb := DFunLike.congr_fun hProductW (V x)
  change 0 = fderiv ℝ F x (fderiv ℝ V x (W x)) +
    fderiv ℝ (fderiv ℝ F) x (W x) (V x) at hVa
  change 0 = fderiv ℝ F x (fderiv ℝ W x (V x)) +
    fderiv ℝ (fderiv ℝ F) x (V x) (W x) at hWb
  rw [hF.isSymmSndFDerivAt (by simp) (W x) (V x)] at hVa
  have hBracket : fderiv ℝ V x (W x) = fderiv ℝ W x (V x) :=
    hInjective (add_right_cancel (hVa.symm.trans hWb))
  rw [(hDu.clm_apply hV.hasFDerivAt).fderiv, (hDu.clm_apply hW.hasFDerivAt).fderiv]
  change fderiv ℝ u x (fderiv ℝ V x (W x)) + fderiv ℝ (fderiv ℝ u) x (W x) (V x) =
    fderiv ℝ u x (fderiv ℝ W x (V x)) + fderiv ℝ (fderiv ℝ u) x (V x) (W x)
  rw [hBracket, hu.isSymmSndFDerivAt (by simp) (W x) (V x)]

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  {O : Set M} (hO : O ⊆ (𝓡∂ 2).interior M)

local notation "V" => (SurfaceCompactSmoothTests O)
local notation "D" => (surfaceDevelopingDualTestEnd c hc hcover κ hκ hImm hO)

/-- The actual two dual developing derivatives commute as endomorphisms
on the common compactly supported smooth test space. -/
theorem surfaceDevelopingDualTestEnd_commute (k l : Fin 2) : Commute (D k) (D l) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change surfaceDevelopingDualDerivative κ k (surfaceDevelopingDualDerivative κ l f.val) x =
    surfaceDevelopingDualDerivative κ l (surfaceDevelopingDualDerivative κ k f.val) x
  by_cases hx : x ∈ tsupport f.val
  · have hxC : x ∈ ⋃ i, (c i).innerSource := by rw [hcover]; trivial
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxC
    let C := c j
    let q := C.coordinates x
    have hxs := C.innerSource_subset_source hj
    have hq : q ∈ C.domain := by
      change q ∈ (C.domain : Set E)
      rw [← C.coordinates_image_source_interior (hc j)]
      exact ⟨x, ⟨hxs, hO (f.property.2.2 hx)⟩, rfl⟩
    have hxs' : x ∈ C.coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using C.source_subset hxs
    have hqinv : C.coordinates.symm q = x := C.coordinates.left_inv hxs'
    let F := κ ∘ C.coordinates.symm
    let u := f.val ∘ C.coordinates.symm
    let B := surfaceDevelopingDualChartVector κ C
    have hOpen : (C.domain : Set E) ∈ 𝓝 q := C.domain.isOpen.mem_nhds hq
    have smoothRead {v : M → E} (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v) :
        ContDiffAt ℝ ∞ (v ∘ C.coordinates.symm) q :=
      ((DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hv j).mono
        (C.domain_subset_coordinateClosure (hc j)) q hq).contDiffAt hOpen
    have hF : ContDiffAt ℝ 2 F q := (smoothRead hκ).of_le (by simp)
    have hu : ContDiffAt ℝ 2 u q :=
      (((DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc f.property.1 j).mono
        (C.domain_subset_coordinateClosure (hc j)) q hq).contDiffAt hOpen).of_le (by simp)
    have hB (r : Fin 2) : DifferentiableAt ℝ (B r) q :=
      (((contDiffOn_surfaceDevelopingDualChartVector κ hκ hImm C (hc j) r) q hq).contDiffAt
        hOpen).differentiableAt (by simp)
    have hBasis (r : Fin 2) : (fun y => fderiv ℝ F y (B r y)) =ᶠ[𝓝 q] fun _ => e r := by
      filter_upwards [hOpen] with y hy
      exact fderiv_surfaceDevelopingDualChartVector κ hκ hImm C (hc j) r hy
    have hDF : Injective (fderiv ℝ F q) := by
      apply LinearMap.injective_iff_surjective.mpr
      intro y
      refine ⟨∑ r : Fin 2, ((EuclideanSpace.basisFun (Fin 2) ℝ).repr y r) • B r q, ?_⟩
      have hBasis' (r : Fin 2) : fderiv ℝ F q (B r q) = e r := (hBasis r).eq_of_nhds
      simp only [map_sum, map_smul]
      calc
        _ = ∑ r : Fin 2, ((EuclideanSpace.basisFun (Fin 2) ℝ).repr y r) • e r := by
          apply Finset.sum_congr rfl
          intro r _
          exact congrArg (fun z : E => ((EuclideanSpace.basisFun (Fin 2) ℝ).repr y r) • z)
            (hBasis' r)
        _ = y := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr y
    have hRead {v : M → ℝ} (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v) (r : Fin 2)
        {y : E} (hy : y ∈ C.domain) :
        surfaceDevelopingDualDerivative κ r v (C.coordinates.symm y) =
          fderiv ℝ (v ∘ C.coordinates.symm) y (B r y) :=
      (surfaceDevelopingDualDerivative_eq_chart κ hκ hImm v C (hc j) r
        (C.domain_subset_coordinateClosure (hc j) hy)).trans
        (surfaceDevelopingDualChartDerivative_eq_fderiv κ hv C (hc j) r hy)
    have hg (r : Fin 2) :
        (surfaceDevelopingDualDerivative κ r f.val ∘ C.coordinates.symm) =ᶠ[𝓝 q]
          fun y => fderiv ℝ u y (B r y) := by
      filter_upwards [hOpen] with y hy
      exact hRead f.property.1 r hy
    have hD (r : Fin 2) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
        (surfaceDevelopingDualDerivative κ r f.val) := (D r f).property.1
    rw [← hqinv, hRead (hD l) k hq, hRead (hD k) l hq, (hg l).fderiv_eq, (hg k).fderiv_eq]
    exact inverseFrame_mixedFDeriv_commute hF hu (hB l) (hB k) hDF (hBasis l) (hBasis k)
  · have hzero (r s : Fin 2) : surfaceDevelopingDualDerivative κ r
        (surfaceDevelopingDualDerivative κ s f.val) x = 0 := by
      by_contra h
      exact hx (tsupport_surfaceDevelopingDualDerivative_subset κ s f.val
        (tsupport_surfaceDevelopingDualDerivative_subset κ r _
          (subset_tsupport _ h)))
    rw [hzero k l, hzero l k]

end PLaplaceGenus

#print axioms PLaplaceGenus.inverseFrame_mixedFDeriv_commute
#print axioms PLaplaceGenus.surfaceDevelopingDualTestEnd_commute
