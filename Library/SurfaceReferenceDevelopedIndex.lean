import SurfacePreferredReferenceTransition
import SurfaceCommonTraceDevelopedField
import SurfaceCommonTraceActualIndices
import Proof.SurfaceCriticalCounting
import SurfacePuncturedDegreeOneTransport
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

open Filter Function Set Metric TauCeti unitInterval InnerProductSpace
open scoped Manifold ContDiff Topology Gradient

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => ChartPlane
local notation "C" => euclideanTwoToComplex
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold HS ∞ M]

private theorem standardComplexFrame_eq_chartComplexIso (x : E) : C x = chartComplexIso x := by
  rw [chartComplexIso_apply]
  have h : x 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      x 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 = x := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  conv_lhs => rw [← h]
  rw [map_add,map_smul,map_smul,euclideanTwoToComplex_basis_zero,euclideanTwoToComplex_basis_one]
  apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]

private theorem realComplexAdjoint_det (L : ℂ →L[ℝ] ℂ) :
    L.adjoint.toLinearMap.det = L.toLinearMap.det := by
  let b := Complex.orthonormalBasisOneI
  rw [← ContinuousLinearMap.adjoint_toLinearMap]
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b,
    Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix]

private theorem invertible_of_injective_equal_finrank
    {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (L : E' →L[ℝ] F') (hL : Injective L) (hdim : Module.finrank ℝ E' = Module.finrank ℝ F') :
    L.IsInvertible :=
  ⟨(L.toLinearMap.linearEquivOfInjective hL hdim).toContinuousLinearEquiv, rfl⟩

set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 210000 in
set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
/-- A negative ordinary PDE index in an oriented reference chart gives
a negative winding for the actual developed differential in that disk. -/
theorem exists_negative_reference_developedDirection
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M)
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS (𝓡 2) κ x))
    (hκRef : ∀ q ∈ c.domain, 0 < (fderiv ℝ (κ ∘ c.coordinates.symm) q).det)
    (f : M → ℝ) (hf : ContMDiff HS IR 1 f) (v : E → ℝ)
    (hv : ContDiffOn ℝ 1 v c.domain)
    (hfv : EqOn f (v ∘ c.coordinates) (c.source ∩ (HS).interior M))
    {x : M}
    (hIndex : HasNegativeChartCriticalIndex ((c.domain : Set E)) v (c.coordinates x)) :
    let Qref (z : ℂ) := c.coordinates.symm (euclideanTwoToComplex.symm (z+C (c.coordinates x)))
    let b := surfaceDevelopingCovector κ f
    ∃ S ρ : ℝ, 0 < S ∧ ∃ (hρ : 0 < ρ) (hρS : ρ ≤ S),
      ∃ F : C({z : ℂ | ‖z‖ ≤ S ∧ z ≠ 0}, Circle),
        (∀ z : {z : ℂ | ‖z‖ ≤ S ∧ z ≠ 0}, (F z : ℂ) = b (Qref z) / ‖b (Qref z)‖) ∧
        circleWinding (puncturedDiskDirectionLoop hρ hρS F) < 0 := by
  intro Qref b
  let q := c.coordinates x
  let base (z : ℂ) := euclideanTwoToComplex.symm (z + C q)
  obtain ⟨m,hm,S,hS,hSD,hIso,hWind⟩ := hIndex
  have hDist (z : ℂ) : dist (base z) q = ‖z‖ := by
    change dist (euclideanTwoToComplex.symm (z+C q)) q = ‖z‖
    calc
      _ = dist (euclideanTwoToComplex.symm (z+C q)) (euclideanTwoToComplex.symm (C q)) := by rw [euclideanTwoToComplex.symm_apply_apply]
      _ = dist (z+C q) (C q) := euclideanTwoToComplex.symm.dist_map _ _
      _ = ‖z‖ := by rw [dist_eq_norm,add_sub_cancel_right]
  have hDom (z : ℂ) (hz : ‖z‖ ≤ S) : base z ∈ (c.domain : Set E) :=
    hSD (mem_closedBall.mpr ((hDist z).trans_le hz))
  have hBase : ContDiff ℝ ∞ base :=
    euclideanTwoToComplex.symm.toContinuousLinearEquiv.contDiff.comp (contDiff_id.add contDiff_const)
  have hQsm (z : ℂ) (hz : ‖z‖ ≤ S) : ContMDiffAt IC HS ∞ Qref z :=
    (referenceInverse_contMDiffAt c hc (hDom z hz)).comp z hBase.contDiffAt.contMDiffAt
  have hRead (z : ℂ) (hz : ‖z‖ ≤ S) : Qref z ∈ c.source ∩ (HS).interior M ∧
      c.coordinates (Qref z) = base z := by
    have hq := hDom z hz
    rw [← c.coordinates_image_source_interior hc] at hq
    obtain ⟨y,hy,hr⟩ := hq
    have hs : y ∈ c.coordinates.source := by
      simpa only [coordinates,OpenPartialHomeomorph.extend_source] using c.source_subset hy.1
    change c.coordinates.symm (base z) ∈ _ ∧ c.coordinates (c.coordinates.symm (base z)) = _
    rw [← hr,c.coordinates.left_inv hs]
    exact ⟨hy,rfl⟩
  have hvEq : EqOn f (v ∘ c.coordinates) (c.source ∩ c.coordinates ⁻¹' (c.domain : Set E)) := by
    intro y hy
    have hq : c.coordinates y ∈ (c.domain : Set E) := hy.2
    rw [← c.coordinates_image_source_interior hc] at hq
    obtain ⟨w,hw,he⟩ := hq
    have hs (z : M) (hz : z ∈ c.source) : z ∈ c.coordinates.source := by
      simpa only [coordinates,OpenPartialHomeomorph.extend_source] using c.source_subset hz
    have heq := c.coordinates.injOn (hs w hw.1) (hs y hy.1) he
    exact hfv ⟨hy.1,heq ▸ hw.2⟩
  have hb₀ (z : ℂ) (hz : ‖z‖ ≤ S) (hne : z ≠ 0) : b (Qref z) ≠ 0 := by
    intro hzero
    have ⟨hzS,hzQ⟩ := hRead z hz
    have hqD := hDom z hz
    have hv0 := (boundaryExtension_covector_eq_zero_iff c hc c.domain.isOpen hv hvEq
      ⟨hzS.1,show c.coordinates (Qref z) ∈ (c.domain : Set E) by rwa [hzQ]⟩).mpr
      ((surfaceDevelopingCovector_eq_zero_iff κ hImm f (Qref z)).mp hzero)
    rw [hzQ] at hv0
    have he := (hIso (base z) (mem_closedBall.mpr ((hDist z).trans_le hz))).mp hv0
    exact hne (norm_eq_zero.mp ((hDist z).symm.trans (by rw [he,dist_self])))
  have hbc := continuous_surfaceDevelopingCovector_of_c1 κ hκ hImm hf
  let disk := {z : ℂ | ‖z‖ ≤ S ∧ z ≠ 0}
  let W (z : disk) := b (Qref z)
  have hW : Continuous W := by
    have hC : ContinuousOn Qref {z : ℂ | ‖z‖ ≤ S} :=
      fun z hz => (hQsm z hz).continuousAt.continuousWithinAt
    exact hbc.comp (hC.comp_continuous continuous_subtype_val fun z => z.property.1)
  let F : C(disk,Circle) := ⟨fun z => normalizeComplex (W z) (hb₀ z z.2.1 z.2.2),
    continuous_normalizeComplex W hW (fun z => hb₀ z z.2.1 z.2.2)⟩
  refine ⟨S,S / 2,hS,half_pos hS,half_le_self hS.le,F,fun z => coe_normalizeComplex (W z) (hb₀ z z.2.1 z.2.2),?_⟩
  let ρ := S / 2
  have hρ : 0 < ρ := half_pos hS
  have hρS : ρ ≤ S := half_le_self hS.le
  obtain ⟨w,hw,hclose,hzero,hwind⟩ := hWind ρ hρ hρS
  let G (z : ℂ) := C (κ (Qref z))
  let B (z : ℂ) := fderiv ℝ G z
  have hG (z : ℂ) (hz : ‖z‖ ≤ S) : ContDiffAt ℝ ∞ G z :=
    (euclideanTwoToComplex.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp z
      (hκ.contMDiffAt.comp z (hQsm z hz))).contDiffAt
  have hBcont : ContinuousOn B (closedBall (0 : ℂ) S) := by
    intro z hz
    have hBz : ContDiffAt ℝ 0 B z :=
      (hG z (mem_closedBall_zero_iff.mp hz)).fderiv_right (by simp)
    exact hBz.continuousAt.continuousWithinAt
  have hBD (z : ℂ) (hz : ‖z‖ ≤ S) : B z =
      euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ (κ ∘ c.coordinates.symm) (base z)).comp
          euclideanTwoToComplex.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    let L := euclideanTwoToComplex.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hLin : HasFDerivAt base L z := by
      have hd := (L.hasFDerivAt (x := z)).add_const q
      apply hd.congr_of_eventuallyEq
      exact Eventually.of_forall fun y => by simp [base,L,map_add]
    have hGz : ContDiffAt ℝ ∞ (κ ∘ c.coordinates.symm) (base z) :=
      (hκ.contMDiffAt.comp _ (referenceInverse_contMDiffAt c hc (hDom z hz))).contDiffAt
    have hD := hGz.differentiableAt (by simp)
    exact (euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
      (hD.hasFDerivAt.comp z hLin)).fderiv
  have hPos (z : ℂ) (hz : ‖z‖ ≤ S) : 0 < (B z).det := by
    have hdet : (B z).det = (fderiv ℝ (κ ∘ c.coordinates.symm) (base z)).det := by
      rw [hBD z hz]
      exact LinearMap.det_conj (fderiv ℝ (κ ∘ c.coordinates.symm) (base z)).toLinearMap
        euclideanTwoToComplex.toLinearEquiv
    rw [hdet]
    exact hκRef (base z) (hDom z hz)
  let A : C(closedBall (0 : ℂ) S, ℂ →L[ℝ] ℂ) :=
    ⟨fun z => (B z).adjoint,ContinuousLinearMap.adjoint.continuous.comp
      (hBcont.comp_continuous continuous_subtype_val Subtype.property)⟩
  have hA (z : closedBall (0 : ℂ) S) : 0 < (complexRealJacobian (A z)).det := by
    rw [complex_winding_det_eq_linearMap_det]
    change 0 < (B z).adjoint.toLinearMap.det
    rw [realComplexAdjoint_det]
    exact hPos z (mem_closedBall_zero_iff.mp z.property)
  let qρ (t : I) : closedBall (0 : ℂ) S :=
    ⟨puncturedDiskCircle hρ hρS t,(mem_closedBall_zero_iff.mpr (puncturedDiskCircle hρ hρS t).2.1)⟩
  have hqρ : Continuous qρ := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (continuous_puncturedDiskCircle hρ hρS)
  have hqLoop : qρ 0 = qρ 1 := by
    apply Subtype.ext
    simp only [qρ,puncturedDiskCircle,Path.source,Path.target]
  let w₀ : C(I,ℂ) := ⟨fun t => W (puncturedDiskCircle hρ hρS t),
    hW.comp (continuous_puncturedDiskCircle hρ hρS)⟩
  have hw₀ (t : I) : w₀ t ≠ 0 := hb₀ _ (puncturedDiskCircle hρ hρS t).2.1
    (puncturedDiskCircle hρ hρS t).2.2
  have hw₀loop : w₀ 0 = w₀ 1 := by
    apply congrArg W
    apply Subtype.ext
    simp only [puncturedDiskCircle,Path.source,Path.target]
  have hField (z : ℂ) (hz : ‖z‖ ≤ S) :
      (B z).adjoint (b (Qref z)) = ∇ (f ∘ Qref) z := by
    have hKer : (B z).toLinearMap.ker = ⊥ := by
      by_contra hne
      exact (hPos z hz).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
    have hKi : (B z).IsInvertible := invertible_of_injective_equal_finrank _
      (LinearMap.ker_eq_bot.mp hKer) rfl
    have hQm := (hQsm z hz).mdifferentiableAt (by simp)
    have hκm := hκ.mdifferentiableAt (by simp) (x := Qref z)
    let K : E →L[ℝ] E := mfderiv HS (𝓡 2) κ (Qref z)
    have hκi : (mfderiv HS (𝓡 2) κ (Qref z)).IsInvertible :=
      invertible_of_injective_equal_finrank K (hImm _) rfl
    have hQinj : Injective (mfderiv IC HS Qref z) := by
      intro y y' hy
      apply hKi.injective
      change fderiv ℝ (C ∘ κ ∘ Qref) z y = fderiv ℝ (C ∘ κ ∘ Qref) z y'
      rw [fderiv_complex_developingChart κ Qref z hκm hQm]
      exact congrArg (fun w => C (mfderiv HS (𝓡 2) κ (Qref z) w)) hy
    have hQi : (mfderiv IC HS Qref z).IsInvertible :=
      invertible_of_injective_equal_finrank (mfderiv IC HS Qref z : ℂ →L[ℝ] E) hQinj
        euclideanTwoToComplex.symm.toLinearEquiv.finrank_eq
    have he := surfaceDevelopingCovector_eq_adjoint_inverse_gradient κ Qref z hκm
      (hf.mdifferentiableAt (by simp)) hQm hκi hQi
    change b (Qref z) = (B z).inverse.adjoint (∇ (f ∘ Qref) z) at he
    rw [he]
    change ((B z).adjoint.comp (B z).inverse.adjoint) (∇ (f ∘ Qref) z) = ∇ (f ∘ Qref) z
    simp only [← ContinuousLinearMap.adjoint_comp,hKi.inverse_comp_self,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply]
  have hGrad (z : ℂ) (hz : ‖z‖ ≤ S) :
      ∇ (f ∘ Qref) z = C (∇ v (base z)) := by
    have hzD := hDom z hz
    have he : f ∘ Qref =ᶠ[𝓝 z] v ∘ base := by
      have hopen := hBase.continuous.continuousAt.preimage_mem_nhds (c.domain.isOpen.mem_nhds hzD)
      filter_upwards [hopen] with y hy
      have hy' : base y ∈ (c.domain : Set E) := hy
      rw [← c.coordinates_image_source_interior hc] at hy'
      obtain ⟨u,hu,he⟩ := hy'
      have hs : u ∈ c.coordinates.source := by
        simpa only [coordinates,OpenPartialHomeomorph.extend_source] using c.source_subset hu.1
      change f (c.coordinates.symm (base y)) = v (base y)
      rw [← he,c.coordinates.left_inv hs]
      exact hfv hu
    rw [he.gradient_eq]
    let L := euclideanTwoToComplex.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hLin : HasFDerivAt base L z := by
      apply ((L.hasFDerivAt (x := z)).add_const q).congr_of_eventuallyEq
      exact Eventually.of_forall (fun y => by simp [base,L,map_add])
    have hvz := (hv (base z) hzD).contDiffAt (c.domain.isOpen.mem_nhds hzD)
    have hF := ((hvz.differentiableAt one_ne_zero).hasFDerivAt.comp z hLin).fderiv
    apply (toDual ℝ ℂ).injective
    rw [toDual_gradient, hF]
    ext y
    change fderiv ℝ v (base z) (euclideanTwoToComplex.symm y) =
      toDual ℝ ℂ (C (∇ v (base z))) y
    rw [← toDual_gradient, toDual_apply_apply, toDual_apply_apply,
      euclideanTwoToComplex.inner_map_eq_flip]
  have hwEq (t : I) : w t = A (qρ t) (w₀ t) := by
    let z := (puncturedDiskCircle hρ hρS t : ℂ)
    have hz := (puncturedDiskCircle hρ hρS t).2.1
    have hp : chartComplexIso.symm (planarCirclePath (chartComplexIso q) ρ t) = base z := by
      apply euclideanTwoToComplex.injective
      rw [standardComplexFrame_eq_chartComplexIso,chartComplexIso.apply_symm_apply]
      simp only [base,z,LinearIsometryEquiv.apply_symm_apply,planarCirclePath,
        ContinuousMap.coe_mk, puncturedDiskCircle,Complex.real_smul]
      rw [← standardComplexFrame_eq_chartComplexIso,add_comm]
    have hwe := hw t
    dsimp only at hwe
    rw [hp, ← chartComplexIso_gradient_eq_coordinate, ← standardComplexFrame_eq_chartComplexIso,
      ← hGrad z hz, ← hField z hz] at hwe
    exact hwe
  have hFrame := complexWinding_eq_of_realLinear_positive_frame
    (convex_closedBall (0 : ℂ) S) ⟨qρ,hqρ⟩ hqLoop A hA w₀ hw₀loop hw₀
    (normalizedComplexLoop w hclose hzero) (fun t => by
      rw [show ((normalizedComplexLoop w hclose hzero) t : ℂ) = w t / ‖w t‖ from rfl,
        hwEq t]
      rfl)
  have hPosLoop : circleWinding (puncturedDiskDirectionLoop hρ hρS F) =
      circleWinding (normalizedComplexLoop w₀ hw₀loop hw₀) :=
    circleWinding_eq_of_pointwise_eq _ _ (fun t => rfl)
  rw [hPosLoop, ← hFrame]
  change complexLoopWinding w hclose hzero < 0
  rw [hwind]
  exact neg_lt_zero.mpr (by exact_mod_cast hm)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_negative_reference_developedDirection
