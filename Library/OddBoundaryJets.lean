import FlatBoundaryParity
import Mathlib.Topology.Piecewise

noncomputable section

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Metric
open scoped Topology ContDiff

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] (E →L[ℝ] ℝ)

/-- Odd reflection of a (C^2) Dirichlet jet across the flat face. Its
one-sided jet data determine the classical derivative and Hessian of the
extension when the pure normal Hessian entry vanishes on the face. -/
theorem contDiffOn_flatOddExtension_of_boundaryJets
    (k : Fin 2) (r : ℝ)
    {u : E → ℝ} {d : E → G} {h : E → H}
    (hzero : ∀ x ∈ ball (0 : E) r, x k = 0 → u x = 0)
    (hD : ∀ x ∈ flatPositive (flatCoordinateL k) (ball 0 r),
      HasFDerivWithinAt u (d x) (flatPositive (flatCoordinateL k) (ball 0 r)) x)
    (hH : ∀ x ∈ flatPositive (flatCoordinateL k) (ball 0 r),
      HasFDerivWithinAt d (h x) (flatPositive (flatCoordinateL k) (ball 0 r)) x)
    (hHcont : ContinuousOn h (flatPositive (flatCoordinateL k) (ball 0 r)))
    (hNN : ∀ x ∈ ball (0 : E) r, x k = 0 →
      h x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) = 0) :
    ContDiffOn ℝ 2 (flatOddExtension k u) (ball 0 r) ∧
      EqOn (fderiv ℝ (flatOddExtension k u)) d (flatPositive (flatCoordinateL k) (ball 0 r)) ∧
      EqOn (fderiv ℝ (fderiv ℝ (flatOddExtension k u))) h
        (flatPositive (flatCoordinateL k) (ball 0 r)) := by
  let U : Set E := ball 0 r
  let ℓ := flatCoordinateL k
  let A := flatPositive ℓ U
  let B := flatNegative ℓ U
  let R := flatReflection k
  let L : E →L[ℝ] E := R.toContinuousLinearEquiv.toContinuousLinearMap
  let p : G →L[ℝ] G := (ContinuousLinearMap.compL ℝ E E ℝ).flip L
  let pre : H →L[ℝ] H :=
    ContinuousLinearMap.flipₗᵢ ℝ H (E →L[ℝ] E) H (ContinuousLinearMap.compL ℝ E E G) L
  let q : H →L[ℝ] H := (ContinuousLinearMap.compL ℝ E G G p).comp pre
  let um (x : E) := -u (R x)
  let dm (x : E) := -p (d (R x))
  let hm (x : E) := -q (h (R x))
  let dbar (x : E) := if 0 ≤ ℓ x then d x else dm x
  let hbar (x : E) := if 0 ≤ ℓ x then h x else hm x
  let ubar := flatOddExtension k u
  have hMap : MapsTo R B A := by
    intro x hx
    have hx' : x ∈ U ∧ x k ≤ 0 := hx
    exact ⟨by simpa only [U, mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hx'.1,
      by
        change 0 ≤ R x k
        simpa only [R, flatReflection_same, neg_nonneg] using hx'.2⟩
  have hDm (x : E) (hx : x ∈ B) : HasFDerivWithinAt um (dm x) B x := by
    have h := ((hD (R x) (hMap hx)).comp x L.hasFDerivAt.hasFDerivWithinAt hMap).neg
    exact h
  have hHm (x : E) (hx : x ∈ B) : HasFDerivWithinAt dm (hm x) B x := by
    have h := (p.hasFDerivAt.comp_hasFDerivWithinAt x
      ((hH (R x) (hMap hx)).comp x L.hasFDerivAt.hasFDerivWithinAt hMap)).neg
    exact h
  let negIso : H ≃ₗᵢ[ℝ] H := LinearIsometryEquiv.neg ℝ
  have hhm : ContinuousOn hm B :=
    negIso.continuous.comp_continuousOn
      (q.continuous.comp_continuousOn (hHcont.comp R.continuous.continuousOn hMap))
  have hmatching (x : E) (hx : x ∈ U) (hx₀ : ℓ x = 0) :
      u x = um x ∧ d x = dm x ∧ h x = hm x := by
    have hx₀' : x k = 0 := hx₀
    have hxR : R x = x := flatReflection_apply_of_zero k hx₀'
    obtain ⟨hdp, hhp⟩ :=
      flatDirichletJet_reflection_parity k isOpen_ball hzero hD hH hx hx₀' (hNN x hx hx₀')
    refine ⟨?_, ?_, ?_⟩
    · simp only [um, hxR, hzero x hx hx₀', neg_zero]
    · ext y
      change d x y = -d (R x) (R y)
      rw [hxR]
      exact hdp y
    · ext y z
      change h x y z = -h (R x) (R y) (R z)
      rw [hxR]
      exact hhp y z
  have hdbar (x : E) (hx : x ∈ U) : HasFDerivAt ubar (dbar x) x :=
    hasFDerivAt_flatGlue ℓ isOpen_ball hD hDm
      (fun y hy he => (hmatching y hy he).1) (fun y hy he => (hmatching y hy he).2.1) hx
  have hhbar (x : E) (hx : x ∈ U) : HasFDerivAt dbar (hbar x) x :=
    hasFDerivAt_flatGlue ℓ isOpen_ball hH hHm
      (fun y hy he => (hmatching y hy he).2.1) (fun y hy he => (hmatching y hy he).2.2) hx
  have hhbarCont : ContinuousOn hbar U := by
    let S : Set E := {x | 0 ≤ ℓ x}
    have hS : IsClosed S := isClosed_le continuous_const ℓ.continuous
    have hcS : closure Sᶜ ⊆ {x : E | ℓ x ≤ 0} :=
      closure_minimal (fun x hx => show ℓ x ≤ 0 from (lt_of_not_ge (show ¬0 ≤ ℓ x from hx)).le)
        (isClosed_le ℓ.continuous continuous_const)
    apply ContinuousOn.if
    · intro x hx
      have hx' : x ∈ U ∩ frontier S := hx
      have hxS : 0 ≤ ℓ x := by
        have hh : x ∈ closure S := hx'.2.1
        rw [hS.closure_eq] at hh
        exact hh
      have hzero' : ℓ x = 0 := by
        by_contra hn
        have hpos : 0 < ℓ x := lt_of_le_of_ne hxS (ne_comm.mp hn)
        have hmem : x ∈ interior S := mem_interior_iff_mem_nhds.2
          ((ℓ.continuous.continuousAt.eventually (lt_mem_nhds hpos)).mono fun _ hy => hy.le)
        exact hx'.2.2 hmem
      exact (hmatching x hx.1 hzero').2.2
    · change ContinuousOn h (U ∩ closure S)
      rw [hS.closure_eq]
      exact hHcont
    · change ContinuousOn hm (U ∩ closure Sᶜ)
      exact hhm.mono (inter_subset_inter_right U hcS)
  have hHread : EqOn (fderiv ℝ dbar) hbar U := fun x hx => (hhbar x hx).fderiv
  have hdcont : ContDiffOn ℝ (0 + 1) dbar U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).2
      ⟨fun x hx => (hhbar x hx).differentiableAt.differentiableWithinAt, by simp,
        (contDiffOn_zero.mpr hhbarCont).congr hHread⟩
  have hDread : EqOn (fderiv ℝ ubar) dbar U := fun x hx => (hdbar x hx).fderiv
  have hucont : ContDiffOn ℝ ((0 + 1) + 1) ubar U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).2
      ⟨fun x hx => (hdbar x hx).differentiableAt.differentiableWithinAt, by simp,
        hdcont.congr hDread⟩
  refine ⟨hucont, ?_, ?_⟩
  · intro x hx
    rw [hDread hx.1]
    exact ite_eq_left hx.2
  · intro x hx
    have he : fderiv ℝ ubar =ᶠ[𝓝 x] dbar :=
      (isOpen_ball.eventually_mem hx.1).mono fun y hy => hDread hy
    rw [he.fderiv_eq (𝕜 := ℝ), hHread hx.1]
    exact ite_eq_left hx.2

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_flatOddExtension_of_boundaryJets
