import SurfaceDevelopingDualFields

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function Matrix
open scoped ContDiff Manifold Matrix Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

private theorem contDiffOn_surfaceDevelopingJacobian_domain
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (i j : Fin 2) : ContDiffOn ℝ ∞ (fun y => surfaceDevelopingJacobian κ c y i j) c.domain := by
  have hC := DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff (fun _ : Unit => c)
    (fun _ => hc) hκ ()
  have hder := (hC.mono (c.domain_subset_coordinateClosure hc)).fderiv_of_isOpen (m := ∞) c.domain.isOpen (by simp)
  let A : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ E (e j))
  apply (A.contDiff.comp_contDiffOn hder).congr
  intro q hq
  rw [surfaceDevelopingJacobian_eq_fderiv κ hκ c hc hq]
  change euclideanJacobian (fderiv ℝ (κ ∘ c.coordinates.symm) q) i j =
    (fderiv ℝ (κ ∘ c.coordinates.symm) q (e j)) i
  rw [euclideanJacobian, LinearMap.toMatrix_apply]
  rfl

/-- The coframe dual vector in the Euclidean coordinates of a surface chart. -/
def surfaceDevelopingDualChartVector (κ : M → E) (c : RelativelyCompactSurfaceChart M)
    (k : Fin 2) (q : E) : E :=
  WithLp.toLp 2 ((surfaceDevelopingJacobian κ c q)⁻¹ *ᵥ Pi.single k (1 : ℝ))

theorem contDiffOn_surfaceDevelopingDualChartVector
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (k : Fin 2) : ContDiffOn ℝ ∞ (surfaceDevelopingDualChartVector κ c k) c.domain := by
  let P := surfaceDevelopingJacobian κ c
  have hP (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q => P q i j) c.domain :=
    contDiffOn_surfaceDevelopingJacobian_domain κ hκ c hc i j
  have hd : ContDiffOn ℝ ∞ (fun q => (P q).det) c.domain := by
    simp_rw [Matrix.det_fin_two]
    exact ((hP 0 0).mul (hP 1 1)).sub ((hP 0 1).mul (hP 1 0))
  have hd' := hd.inv fun q hq => surfaceDevelopingJacobian_det_ne_zero_of_injective_mfderiv
    κ hκ hImm c hc (c.domain_subset_coordinateClosure hc hq)
  have hAdj (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q => (P q).adjugate i j) c.domain := by
    fin_cases i <;> fin_cases j
    · exact (hP 1 1).congr fun q _ => by rw [Matrix.adjugate_fin_two]; rfl
    · exact (hP 0 1).neg.congr fun q _ => by rw [Matrix.adjugate_fin_two]; rfl
    · exact (hP 1 0).neg.congr fun q _ => by rw [Matrix.adjugate_fin_two]; rfl
    · exact (hP 0 0).congr fun q _ => by rw [Matrix.adjugate_fin_two]; rfl
  have hInv (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q => (P q)⁻¹ i j) c.domain := by
    apply (hd'.mul (hAdj i j)).congr
    intro q _
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    rfl
  have hF₀ : ContDiffOn ℝ ∞ (fun q => (P q)⁻¹ *ᵥ Pi.single k (1 : ℝ)) c.domain := by
    apply contDiffOn_pi.2
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffOn.sum fun j _ => (hInv i j).mul contDiffOn_const
  exact
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp_contDiffOn hF₀

/-- The developing Jacobian sends the dual chart vector to the corresponding
constant Euclidean basis vector. -/
theorem fderiv_surfaceDevelopingDualChartVector
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (k : Fin 2) {q : E} (hq : q ∈ c.domain) :
    fderiv ℝ (κ ∘ c.coordinates.symm) q (surfaceDevelopingDualChartVector κ c k q) = e k := by
  let P := surfaceDevelopingJacobian κ c q
  let L := fderiv ℝ (κ ∘ c.coordinates.symm) q
  let v := surfaceDevelopingDualChartVector κ c k q
  have hP : IsUnit P.det := isUnit_iff_ne_zero.mpr
    (surfaceDevelopingJacobian_det_ne_zero_of_injective_mfderiv κ hκ hImm c hc
      (c.domain_subset_coordinateClosure hc hq))
  have hL : euclideanJacobian L = P := (surfaceDevelopingJacobian_eq_fderiv κ hκ c hc hq).symm
  have hA : WithLp.ofLp (L v) = euclideanJacobian L *ᵥ WithLp.ofLp v := by
    have h := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap v
    exact h.symm
  have hv : WithLp.ofLp (L v) = WithLp.ofLp (e k) := by
    rw [hA, hL, show WithLp.ofLp v = P⁻¹ *ᵥ Pi.single k 1 from rfl,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec,
      EuclideanSpace.basisFun_apply]
    rfl
  exact congrArg (WithLp.toLp 2) hv

theorem contDiffOn_surfaceDevelopingDualChartDerivative
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (k : Fin 2) : ContDiffOn ℝ ∞ (surfaceDevelopingDualChartDerivative κ f c k) c.domain := by
  have hF := contDiffOn_surfaceDevelopingDualChartVector κ hκ hImm c hc k
  have hfK := DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff (fun _ : Unit => c)
    (fun _ => hc) hf ()
  have hfD := (hfK.mono (c.domain_subset_coordinateClosure hc)).fderiv_of_isOpen (m := ∞) c.domain.isOpen (by simp)
  exact (hfD.clm_apply hF).congr fun q hq =>
    surfaceDevelopingDualChartDerivative_eq_fderiv κ hf c hc k hq

/-- A dual coframe derivative preserves smoothness for an interior-supported
test. Its support is contained in the support of the input function. -/
theorem contMDiff_surfaceDevelopingDualDerivative_of_tsupport_interior
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hfs : tsupport f ⊆ (𝓡∂ 2).interior M) (k : Fin 2) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (surfaceDevelopingDualDerivative κ k f) := by
  intro x
  by_cases hx : x ∈ tsupport f
  · have hxC : x ∈ ⋃ i, (c i).innerSource := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxC
    let C := c i
    have hxs := C.innerSource_subset_source hi
    let W := C.source ∩ (𝓡∂ 2).interior M
    have hW : IsOpen W := C.isOpen_source.inter ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))
    have hmem : x ∈ W := ⟨hxs, hfs hx⟩
    have hq (y : M) (hy : y ∈ W) : C.coordinates y ∈ (C.domain : Set E) := by
      rw [← C.coordinates_image_source_interior (hc i)]
      exact ⟨y, hy, rfl⟩
    have hd := ((contDiffOn_surfaceDevelopingDualChartDerivative κ hκ hImm hf C (hc i) k)
      (C.coordinates x) (hq x hmem)).contDiffAt (C.domain.isOpen.mem_nhds (hq x hmem))
    have hCoord : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ C.coordinates x :=
      C.chart.contMDiffAt_extend (IsManifold.subset_maximalAtlas (hc i)) (C.source_subset hxs)
    apply (hd.contMDiffAt.comp x hCoord).congr_of_eventuallyEq
    filter_upwards [hW.mem_nhds hmem] with y hy
    have hys : y ∈ C.coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using C.source_subset hy.1
    have hr := surfaceDevelopingDualDerivative_eq_chart κ hκ hImm f C (hc i) k
      (C.domain_subset_coordinateClosure (hc i) (hq y hy))
    rw [C.coordinates.left_inv hys] at hr
    exact hr
  · have hn : x ∉ tsupport (surfaceDevelopingDualDerivative κ k f) :=
      fun h => hx (tsupport_surfaceDevelopingDualDerivative_subset κ k f h)
    exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_surfaceDevelopingDualChartVector
#print axioms PLaplaceGenus.fderiv_surfaceDevelopingDualChartVector
#print axioms PLaplaceGenus.contDiffOn_surfaceDevelopingDualChartDerivative
#print axioms PLaplaceGenus.contMDiff_surfaceDevelopingDualDerivative_of_tsupport_interior
