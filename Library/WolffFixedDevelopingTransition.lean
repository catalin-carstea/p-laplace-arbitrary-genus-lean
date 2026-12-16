import WolffLocalDevelopingArea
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

/-- Read the unmodulated developing coordinates from a fixed chart on a
protected compact window, with fixed jet and determinant bounds. -/
theorem exists_fixed_developingTransition
    (C : RelativelyCompactSurfaceChart M) (hc : C.chart ∈ atlas H M)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ) (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (e : OpenPartialHomeomorph M E) (he : EqOn e κ e.source)
    {K : Set E} (hK : IsCompact K) (hKD : K ⊆ C.domain)
    (hKe : MapsTo C.coordinates.symm K e.source) :
    ∃ (g : E → E) (L m : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) g ∧ 0 ≤ L ∧ 0 < m ∧ InjOn g K ∧
      (∀ q ∈ K, g =ᶠ[𝓝 q] κ ∘ C.coordinates.symm) ∧
      (∀ q ∈ K, g q ∈ e.target ∧ e.symm (g q) = C.coordinates.symm q ∧
        m ≤ |(fderiv ℝ g q).det|) ∧
      ∀ q ∈ K, ‖iteratedFDeriv ℝ 1 g q‖ ≤ L ∧ ‖iteratedFDeriv ℝ 2 g q‖ ≤ L := by
  let f := κ ∘ C.coordinates.symm
  have hDomainClosure := C.domain_subset_coordinateClosure hc
  have hSmooth : ContDiffOn ℝ ∞ f C.domain :=
    (DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff
      (fun _ : Unit => C) (fun _ => hc) hκ ()).mono hDomainClosure
  obtain ⟨g,hg,_,_,hNear⟩ := exists_contDiff_compactSupport_eq_near_compact
    hK C.domain.isOpen hKD hSmooth
  have hValue (q : E) (hq : q ∈ K) : g q = e (C.coordinates.symm q) :=
    (hNear q hq).self_of_nhds.trans (he (hKe hq)).symm
  have hDet (q : E) (hq : q ∈ K) : (fderiv ℝ g q).det ≠ 0 := by
    rw [(hNear q hq).fderiv_eq]
    have hNZ := surfaceDevelopingJacobian_det_ne_zero_of_injective_mfderiv
      κ hκ hImm C hc (hDomainClosure (hKD hq))
    rwa [surfaceDevelopingJacobian_eq_fderiv κ hκ C hc (hKD hq),
      euclideanJacobian,LinearMap.det_toMatrix] at hNZ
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
    have hr : C.coordinates.symm x = C.coordinates.symm y :=
      e.injOn (hKe hx) (hKe hy) ((hValue x hx).symm.trans (hxy.trans (hValue y hy)))
    exact (referenceInteriorBranch C hc).symm.injOn (hKD hx) (hKD hy) hr
  · intro q hq
    have hq' : C.coordinates.symm q ∈ e.source := hKe hq
    exact ⟨hValue q hq ▸ e.map_source hq',
      (congrArg e.symm (hValue q hq)).trans (e.left_inv hq'),hmFloor q hq⟩
  · intro q hq
    exact ⟨(hL₁ q hq).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hL₂ q hq).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_fixed_developingTransition
