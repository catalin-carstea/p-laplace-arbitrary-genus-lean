import SurfaceDevelopingOrientationSign
import SurfaceDevelopingCovectorChart
import SurfaceCharts
import Proof.OrientedComplexFrameWinding

noncomputable section

open Function Set Filter TauCeti Metric Bundle
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "C" => euclideanTwoToComplex
local notation "IC" => 𝓘(ℝ, ℂ)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- The complex winding determinant is the real linear-map determinant. -/
theorem complex_winding_det_eq_linearMap_det (D : ℂ →L[ℝ] ℂ) :
    (complexRealJacobian D).det = D.toLinearMap.det := by
  have hm : complexRealJacobian D = LinearMap.toMatrix Complex.basisOneI Complex.basisOneI D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [complexRealJacobian, LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  rw [hm,LinearMap.det_toMatrix]

omit [T2Space M] in
/-- The reference inverse is smooth on the actual interior chart domain. -/
theorem referenceInverse_contMDiffAt
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M)
    {q : E} (hq : q ∈ c.domain) :
    ContMDiffAt (𝓡 2) HS ∞ c.coordinates.symm q := by
  have htar : (c.domain : Set E) ⊆ Set.image HS c.chart.target := by
    intro q hq'
    rw [← c.coordinates_image_source_interior hc] at hq'
    obtain ⟨x,hx,rfl⟩ := hq'
    exact ⟨c.chart x, c.chart.map_source (c.source_subset hx.1), rfl⟩
  have hD := (contMDiffOn_extend_symm (I := HS) (n := ∞)
    (IsManifold.subset_maximalAtlas hc)).mono htar
  exact (hD q hq).contMDiffAt (c.domain.isOpen.mem_nhds hq)

set_option maxHeartbeats 3000000 in
private theorem fderiv_centered_complex_conjugate (g : E → E) {q : E}
    (hg : DifferentiableAt ℝ g q) :
    fderiv ℝ (fun z : ℂ => C (g (euclideanTwoToComplex.symm (z + C q)))) 0 =
      euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ g q).comp euclideanTwoToComplex.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  let K := euclideanTwoToComplex.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hK : HasFDerivAt (fun z : ℂ => euclideanTwoToComplex.symm (z+C q)) K 0 := by
    apply ((K.hasFDerivAt (x := 0)).add_const q).congr_of_eventuallyEq
    exact Eventually.of_forall (fun z => by simp [K,map_add])
  have hQ : euclideanTwoToComplex.symm ((0 : ℂ) + C q) = q := by simp
  have hG : DifferentiableAt ℝ g (euclideanTwoToComplex.symm ((0 : ℂ) + C q)) := hQ.symm ▸ hg
  have hD := euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0
    (hG.hasFDerivAt.comp 0 hK)
  rw [hQ] at hD
  exact hD.fderiv

private theorem centered_complex_conjugate_det (g : E → E) {q : E}
    (hg : DifferentiableAt ℝ g q) :
    (fderiv ℝ (fun z : ℂ => C (g (euclideanTwoToComplex.symm (z+C q)))) 0).det = (fderiv ℝ g q).det := by
  rw [fderiv_centered_complex_conjugate g hg]
  exact LinearMap.det_conj (fderiv ℝ g q).toLinearMap euclideanTwoToComplex.toLinearEquiv

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
/-- Localize the preferred-to-reference chart change, and identify its
degree sign with the orientation correction in the surface index sum. -/
theorem exists_preferredReference_transition
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M)
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (o : Manifold.Orientation HS M (Fin 2))
    {x : M} (hx : x ∈ c.source ∩ (HS).interior M)
    (hκo : Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation κ x)
    (hRef : 0 < (fderiv ℝ (κ ∘ c.coordinates.symm) (c.coordinates x)).det) :
    let J := extChartAt HS x
    let Q (z : ℂ) := J.symm (euclideanTwoToComplex.symm (z + C (J x)))
    let T (z : ℂ) := C (c.coordinates (Q z)) - C (c.coordinates x)
    let Qref (z : ℂ) := c.coordinates.symm (euclideanTwoToComplex.symm (z + C (c.coordinates x)))
    ∃ R > 0, ContinuousOn T (closedBall (0 : ℂ) R) ∧ DifferentiableAt ℝ T 0 ∧ T 0 = 0 ∧
      (∀ z ∈ closedBall (0 : ℂ) R, Qref (T z) = Q z) ∧
      (complexRealJacobian (fderiv ℝ T 0)).det ≠ 0 ∧
      ∀ (l : Manifold.OrientationLift HS M (Fin 2)), o = Manifold.Orientation.mk l →
        (if 0 < (complexRealJacobian (fderiv ℝ T 0)).det then (1 : ℤ) else -1) =
          (l.modelOrientation.signBasis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℤ) *
            (l.signAt x x : ℤ) := by
  intro J Q T Qref
  let q₀ := c.coordinates x
  let s₀ := J x
  let U (z : ℂ) := euclideanTwoToComplex.symm (z + C s₀)
  let Uref (z : ℂ) := euclideanTwoToComplex.symm (z + C q₀)
  have hU₀ : U 0 = s₀ := by simp [U]
  have hUr : ContDiff ℝ ∞ U :=
    euclideanTwoToComplex.symm.toContinuousLinearEquiv.contDiff.comp (contDiff_id.add contDiff_const)
  have hxJ : x ∈ J.source := mem_extChartAt_source x
  have hJ₀ : J.symm s₀ = x := J.left_inv hxJ
  have hQ₀ : Q 0 = x := by change J.symm (U 0) = x; rw [hU₀,hJ₀]
  have hJint : s₀ ∈ interior J.target := (HS).isInteriorPoint_iff.mp hx.2
  have hrng : range HS ∈ 𝓝 s₀ :=
    mem_of_superset (isOpen_interior.mem_nhds hJint)
      (interior_subset.trans (extChartAt_target_subset_range x))
  have hJsm : ContMDiffAt (𝓡 2) HS ∞ J.symm s₀ :=
    (contMDiffWithinAt_extChartAt_symm_range_self x).contMDiffAt hrng
  have hQsm : ContMDiffAt IC HS ∞ Q 0 :=
    (hJsm.comp_of_eq hUr.contDiffAt.contMDiffAt hU₀)
  have hCoord : ContMDiffAt HS (𝓡 2) ∞ c.coordinates x :=
    c.chart.contMDiffAt_extend (IsManifold.subset_maximalAtlas hc) (c.source_subset hx.1)
  have hCsm : ContMDiffAt IC IC ∞ (fun z => C (c.coordinates (Q z))) 0 :=
    euclideanTwoToComplex.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp 0
      (hCoord.comp_of_eq hQsm hQ₀)
  have hTsm : ContDiffAt ℝ ∞ T 0 := (hCsm.contDiffAt.sub contDiffAt_const)
  have hT₀ : T 0 = 0 := by change C (c.coordinates (Q 0)) - C q₀ = 0; rw [hQ₀,sub_self]
  have hQbase : Q ⁻¹' c.source ∈ 𝓝 (0 : ℂ) :=
    hQsm.continuousAt.preimage_mem_nhds (c.isOpen_source.mem_nhds (by rw [hQ₀]; exact hx.1))
  have hUt : U ⁻¹' interior J.target ∈ 𝓝 (0 : ℂ) :=
    hUr.continuous.continuousAt.preimage_mem_nhds (by rw [hU₀]; exact isOpen_interior.mem_nhds hJint)
  obtain ⟨R,hR,hRSub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hQbase hUt)
  have hQref (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) : Qref (T z) = Q z := by
    have hs : Q z ∈ c.coordinates.source := by
      simpa only [coordinates,OpenPartialHomeomorph.extend_source] using c.source_subset (hRSub hz).1
    change c.coordinates.symm (euclideanTwoToComplex.symm (C (c.coordinates (Q z)) - C q₀ + C q₀)) = Q z
    rw [sub_add_cancel,euclideanTwoToComplex.symm_apply_apply,c.coordinates.left_inv hs]
  have hContT : ContinuousOn T (closedBall (0 : ℂ) R) := by
    have hQc : ContinuousOn Q (closedBall (0 : ℂ) R) :=
      (continuousOn_extChartAt_symm x).comp hUr.continuous.continuousOn
        (fun z hz => interior_subset (hRSub hz).2)
    have hcc : ContinuousOn c.coordinates c.source :=
      c.chart.continuousOn_extend.mono (fun _ hz => by
        simpa only [coordinates,OpenPartialHomeomorph.extend_source] using c.source_subset hz)
    exact (euclideanTwoToComplex.continuous.comp_continuousOn (hcc.comp hQc (fun z hz => (hRSub hz).1))).sub
      continuousOn_const
  let Kref (z : ℂ) := C (κ (Qref z))
  let Kpref (z : ℂ) := C (κ (Q z))
  have hq₀ : q₀ ∈ (c.domain : Set E) := by
    rw [← c.coordinates_image_source_interior hc]
    exact ⟨x,hx,rfl⟩
  have hGref : DifferentiableAt ℝ (κ ∘ c.coordinates.symm) q₀ :=
    ((hκ.contMDiffAt.comp q₀ (referenceInverse_contMDiffAt c hc hq₀)).contDiffAt).differentiableAt (by simp)
  have hUrref : ContDiff ℝ ∞ Uref :=
    euclideanTwoToComplex.symm.toContinuousLinearEquiv.contDiff.comp (contDiff_id.add contDiff_const)
  have hGref₀ : DifferentiableAt ℝ (κ ∘ c.coordinates.symm) (Uref 0) := by
    simpa [Uref] using hGref
  have hKref : DifferentiableAt ℝ Kref 0 := by
    have hh := hGref₀.comp 0 (hUrref.differentiable (by simp) 0)
    exact euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp 0 hh
  have hPrefM : mfderiv (𝓡 2) HS J.symm s₀ = ContinuousLinearMap.id ℝ E := by
    rw [← mfderivWithin_of_mem_nhds hrng]
    exact mfderivWithin_range_extChartAt_symm
  have hPrefD : fderiv ℝ (κ ∘ J.symm) s₀ = mfderiv HS (𝓡 2) κ x := by
    have hκd : MDifferentiableAt HS (𝓡 2) κ (J.symm s₀) := hκ.mdifferentiableAt (by simp)
    let L (y : M) : E →L[ℝ] E := mfderiv HS (𝓡 2) κ y
    let A : E →L[ℝ] E := mfderiv (𝓡 2) HS J.symm s₀
    have hPr : HasFDerivAt (κ ∘ J.symm) ((L (J.symm s₀)).comp A) s₀ :=
      (hκd.hasMFDerivAt.comp s₀ ((hJsm.mdifferentiableAt (by simp)).hasMFDerivAt)).hasFDerivAt
    have he := hPr.fderiv
    have hAid : A = ContinuousLinearMap.id ℝ E := hPrefM
    rw [hAid,hJ₀,ContinuousLinearMap.comp_id] at he
    exact he
  have hGpref : DifferentiableAt ℝ (κ ∘ J.symm) s₀ :=
    ((hκ.contMDiffAt.comp s₀ hJsm).contDiffAt).differentiableAt (by simp)
  have hProd : (fderiv ℝ Kpref 0).det = (fderiv ℝ Kref 0).det * (fderiv ℝ T 0).det := by
    have hEv : Kpref =ᶠ[𝓝 0] Kref ∘ T := by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) hR] with z hz
      change C (κ (Q z)) = C (κ (Qref (T z)))
      rw [hQref z hz]
    rw [hEv.fderiv_eq,fderiv_comp 0 (by rw [hT₀]; exact hKref) (hTsm.differentiableAt (by simp))]
    rw [hT₀]
    exact LinearMap.det_comp ..
  have hpRef : 0 < (fderiv ℝ Kref 0).det :=
    (centered_complex_conjugate_det (κ ∘ c.coordinates.symm) hGref).symm ▸ hRef
  have hpPref : (fderiv ℝ Kpref 0).det = (mfderiv HS (𝓡 2) κ x : E →L[ℝ] E).det :=
    (centered_complex_conjugate_det (κ ∘ J.symm) hGpref).trans (congrArg ContinuousLinearMap.det hPrefD)
  obtain ⟨A,hA,_⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).mp hκo
  let B : E ≃L[ℝ] E := A
  have hB : B.toContinuousLinearMap = (mfderiv HS (𝓡 2) κ x : E →L[ℝ] E) := hA
  have hAne : (mfderiv HS (𝓡 2) κ x : E →L[ℝ] E).det ≠ 0 := by
    rw [← hB]
    exact B.toLinearEquiv.isUnit_det'.ne_zero
  have hTd : (fderiv ℝ T 0).det ≠ 0 := by
    intro hz
    rw [hz,mul_zero,hpPref] at hProd
    exact hAne hProd
  refine ⟨R,hR,hContT,hTsm.differentiableAt (by simp),hT₀,hQref,?_ ,?_⟩
  · rwa [complex_winding_det_eq_linearMap_det]
  · intro l hlo
    let L : E →L[ℝ] E := mfderiv HS (𝓡 2) κ x
    have hLc := developingInverse_det_sign_eq_chartSign l κ x (hlo ▸ hκo)
    change (if 0 < L.inverse.toLinearMap.det then (1 : ℤ) else -1) = _ at hLc
    have hInvdet : L.inverse.toLinearMap.det = L.toLinearMap.det⁻¹ := by
      change (mfderiv HS (𝓡 2) κ x : E →L[ℝ] E).inverse.toLinearMap.det =
        (mfderiv HS (𝓡 2) κ x : E →L[ℝ] E).toLinearMap.det⁻¹
      rw [← hB,ContinuousLinearMap.inverse_equiv]
      change B.toLinearEquiv.symm.toLinearMap.det = B.toLinearEquiv.toLinearMap.det⁻¹
      exact B.toLinearEquiv.det_coe_symm
    rw [complex_winding_det_eq_linearMap_det]
    change (if 0 < (fderiv ℝ T 0).toLinearMap.det then (1 : ℤ) else -1) = _
    rw [hInvdet] at hLc
    have hLdet : L.toLinearMap.det = (fderiv ℝ Kref 0).det * (fderiv ℝ T 0).det :=
      hpPref.symm.trans hProd
    have hTest : 0 < L.toLinearMap.det⁻¹ ↔ 0 < (fderiv ℝ T 0).toLinearMap.det := by
      rw [inv_pos,hLdet]
      exact mul_pos_iff_of_pos_left hpRef
    by_cases h : 0 < (fderiv ℝ T 0).toLinearMap.det
    · have h' := hTest.mpr h
      simpa only [h,h',↓reduceIte] using hLc
    · have h' := hTest.not.mpr h
      simpa only [h,h',↓reduceIte] using hLc

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_preferredReference_transition
#print axioms PLaplaceGenus.referenceInverse_contMDiffAt
#print axioms PLaplaceGenus.complex_winding_det_eq_linearMap_det
