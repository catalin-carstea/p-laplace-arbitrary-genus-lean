import WolffDevelopingBranchSmooth
import WolffSmoothChartExtension

noncomputable section

set_option maxHeartbeats 3600000

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Extend the fixed transition from an original developing sheet into
the reference chart on a compact window. Its determinant floor and
jet bounds are fixed before any adapted coordinate change. -/
theorem exists_fixed_referenceTransition
    (C : RelativelyCompactSurfaceChart M) (hc : C.chart ∈ atlas H M)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ) (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (e : OpenPartialHomeomorph M E) (he : EqOn e κ e.source)
    (hSrc : e.source ⊆ C.source ∩ (I).interior M)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ e.target) :
    ∃ (g : E → E) (L m : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) g ∧ 0 ≤ L ∧ 0 < m ∧ InjOn g K ∧
      (∀ q ∈ K, g =ᶠ[𝓝 q] C.coordinates ∘ e.symm) ∧
      (∀ q ∈ K, g q ∈ C.domain ∧ C.coordinates.symm (g q) = e.symm q ∧
        m ≤ |(fderiv ℝ g q).det|) ∧
      ∀ q ∈ K, ‖iteratedFDeriv ℝ 1 g q‖ ≤ L ∧ ‖iteratedFDeriv ℝ 2 g q‖ ≤ L := by
  let B := referenceInteriorBranch C hc
  let T := B.symm.trans e
  have hTs : T.source ⊆ C.domain := fun _ hy => hy.1
  have hTt : T.target = e.target := by
    change (B.symm.trans e).target = _
    rw [OpenPartialHomeomorph.trans_target]
    exact inter_eq_left.mpr fun x hx => hSrc (e.map_target hx)
  have hKT' : K ⊆ T.target := hTt.symm ▸ hKT
  have hSmooth : ContDiffOn ℝ ∞ T.symm T.target :=
    contDiffOn_referenceCoordinates_comp_inverseSheet C hc κ hκ hImm e he
  obtain ⟨g,hg,_,_,hNear⟩ := exists_contDiff_compactSupport_eq_near_compact
    hK T.open_target hKT' hSmooth
  have hDet (q : E) (hq : q ∈ K) : (fderiv ℝ g q).det ≠ 0 := by
    have hqT := hKT' hq
    have hz := T.map_target hqT
    let F := κ ∘ C.coordinates.symm
    have hF : ContDiffOn ℝ ∞ F C.domain :=
      (DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff
        (fun _ : Unit => C) (fun _ => hc) hκ ()).mono (C.domain_subset_coordinateClosure hc)
    have hTF : (T : E → E) =ᶠ[𝓝 (T.symm q)] F := by
      filter_upwards [T.open_source.mem_nhds hz] with x hx
      exact he hx.2
    have hD₁ := ((hF.contDiffAt (C.domain.isOpen.mem_nhds (hTs hz))).differentiableAt
      (by simp)).congr_of_eventuallyEq hTF
    have hD₂ := ((hSmooth q hqT).contDiffAt (T.open_target.mem_nhds hqT)).differentiableAt (by simp)
    have hInv : T ∘ T.symm =ᶠ[𝓝 q] id := by
      filter_upwards [T.open_target.mem_nhds hqT] with y hy
      exact T.right_inv hy
    have hEq := hInv.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp q hD₁ hD₂, fderiv_id] at hEq
    have hDetEq := congrArg ContinuousLinearMap.det hEq
    change LinearMap.det ((fderiv ℝ T (T.symm q)).toLinearMap.comp
      (fderiv ℝ T.symm q).toLinearMap) = LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) at hDetEq
    rw [LinearMap.det_comp, LinearMap.det_id] at hDetEq
    rw [(hNear q hq).fderiv_eq]
    exact fun hz => by
      change (fderiv ℝ T.symm q).toLinearMap.det = 0 at hz
      rw [hz,mul_zero] at hDetEq
      exact zero_ne_one hDetEq
  have hg₃ : ContDiff ℝ (⊤ : ℕ∞) g := hg.of_le (by simp)
  obtain ⟨L₁,hL₁⟩ := hK.exists_bound_of_continuousOn
    ((hg₃.continuous_iteratedFDeriv (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).continuousOn)
  obtain ⟨L₂,hL₂⟩ := hK.exists_bound_of_continuousOn
    ((hg₃.continuous_iteratedFDeriv (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).continuousOn)
  have hM : ∃ m : ℝ, 0 < m ∧ ∀ q ∈ K, m ≤ |(fderiv ℝ g q).det| := by
    by_cases hne : K.Nonempty
    · have hm : Continuous (fun q => |(fderiv ℝ g q).det|) :=
        continuous_abs.comp (ContinuousLinearMap.continuous_det.comp
          (hg₃.continuous_fderiv (by simp)))
      obtain ⟨q,hq,hmin⟩ := hK.exists_isMinOn hne hm.continuousOn
      exact ⟨_,abs_pos.mpr (hDet q hq),fun q hq => hmin hq⟩
    · exact ⟨1,zero_lt_one,fun q hq => (hne ⟨q,hq⟩).elim⟩
  obtain ⟨m,hm,hmFloor⟩ := hM
  refine ⟨g,max 0 (max L₁ L₂),m,hg₃,le_max_left _ _,hm,?_,fun q hq => hNear q hq,?_,?_⟩
  · intro x hx y hy hxy
    exact T.symm.injOn (hKT' hx) (hKT' hy)
      ((hNear x hx).self_of_nhds.symm.trans (hxy.trans (hNear y hy).self_of_nhds))
  · intro q hq
    have heq : g q = B (e.symm q) := (hNear q hq).self_of_nhds
    have hx : e.symm q ∈ B.source := hSrc (e.map_target (hKT hq))
    exact ⟨heq.symm ▸ B.map_source hx,
      (congrArg C.coordinates.symm heq).trans (B.left_inv hx),hmFloor q hq⟩
  · intro q hq
    exact ⟨(hL₁ q hq).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hL₂ q hq).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_fixed_referenceTransition
