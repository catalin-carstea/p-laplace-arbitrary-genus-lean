import SurfaceOrientationForm
import PositivePlaneRotation
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

open Set Function Topology Bundle Filter
open scoped Manifold ContDiff Bundle Topology

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]

private theorem contMDiffOn_tangentForm_apply {U : Set X}
    {B : ∀ x : X, BilinearFiber I₂ x} {v w : ∀ x : X, TangentSpace I₂ x}
    (hB : ContMDiffOn I₂ ((𝓡 2).prod 𝓘(ℝ, BilinearModel EM)) ∞
      (fun x ↦ TotalSpace.mk' (BilinearModel EM) x (B x)) U)
    (hv : ContMDiffOn I₂ (𝓡 2).tangent ∞ (fun x ↦ TotalSpace.mk' EM x (v x)) U)
    (hw : ContMDiffOn I₂ (𝓡 2).tangent ∞ (fun x ↦ TotalSpace.mk' EM x (w x)) U) :
    ContMDiffOn I₂ 𝓘(ℝ) ∞ (fun x ↦ B x (v x) (w x)) U := by
  have h : ContMDiffOn I₂ ((𝓡 2).prod 𝓘(ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial X ℝ) x (B x (v x) (w x))) U :=
    hB.clm_bundle_apply₂ hv hw
  intro x hx
  have hh := (contMDiffWithinAt_totalSpace_iff.mp (h x hx)).2
  simpa [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply]
    using hh

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
/-- A smooth Riemannian metric and a smooth orienting area form on a surface
determine a smooth positive quarter-turn of its tangent bundle. -/
theorem exists_smoothPositiveSurfaceRotation
    (g : ContMDiffRiemannianMetric I₂ ∞ EM (TangentSpace I₂ : X → Type _))
    (A : AreaFormOn I₂ X univ) :
    ∃ J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : X ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x),
      (∀ x v, J x (J x v) = -v) ∧
      (∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w) ∧
      (∀ x v w, A.form x (J x v) (J x w) = A.form x v w) ∧
      ∀ x v, v ≠ 0 → 0 < A.form x v (J x v) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let J (x : X) : TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x :=
    positivePlaneRotation b (g.inner x) (A.form x)
  have hJ (x : X) : IsPositivePlaneRotation (V := EM) (g.inner x) (A.form x) (J x) :=
    positivePlaneRotation_spec b (g.inner x) (A.form x) (g.symm x) (g.pos x)
      (A.skew x (mem_univ x)) (A.nonzero x (mem_univ x))
  have hsJ : ContMDiff I₂ ((𝓡 2).prod 𝓘(ℝ, EM →L[ℝ] EM)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM) x (J x)) := by
    intro x
    let e := trivializationAt EM (TangentSpace I₂) x
    let U := e.baseSet
    let V (i : Fin 2) (y : X) : EM := e.localFrame b i y
    let G (y : X) : PlaneBilinear (V := EM) := g.inner y
    let F (y : X) : PlaneBilinear (V := EM) := A.form y
    have hU : IsOpen U := e.open_baseSet
    have hxU : x ∈ U := FiberBundle.mem_baseSet_trivializationAt' x
    have hV (i : Fin 2) :
        ContMDiffOn I₂ (𝓡 2).tangent ∞ (fun y ↦ TotalSpace.mk' EM (E := TangentSpace I₂) y (V i y)) U :=
      e.contMDiffOn_localFrame_baseSet ∞ b i
    let a (y : X) := G y (V 0 y) (V 0 y)
    let p (y : X) := G y (V 0 y) (V 1 y)
    let c (y : X) := G y (V 1 y) (V 1 y)
    let k (y : X) := F y (V 0 y) (V 1 y)
    let Δ (y : X) := a y * c y - p y ^ 2
    let r (y : X) := (k y / |k y|) / Real.sqrt (Δ y)
    have ha : ContMDiffOn I₂ 𝓘(ℝ) ∞ a U :=
      contMDiffOn_tangentForm_apply g.contMDiff.contMDiffOn (hV 0) (hV 0)
    have hp : ContMDiffOn I₂ 𝓘(ℝ) ∞ p U :=
      contMDiffOn_tangentForm_apply g.contMDiff.contMDiffOn (hV 0) (hV 1)
    have hc : ContMDiffOn I₂ 𝓘(ℝ) ∞ c U :=
      contMDiffOn_tangentForm_apply g.contMDiff.contMDiffOn (hV 1) (hV 1)
    have hk : ContMDiffOn I₂ 𝓘(ℝ) ∞ k U :=
      contMDiffOn_tangentForm_apply (A.smooth.mono (subset_univ _)) (hV 0) (hV 1)
    have hΔ : ContMDiffOn I₂ 𝓘(ℝ) ∞ Δ U := (ha.mul hc).sub (hp.pow 2)
    let B (y : X) (hy : y ∈ U) : Module.Basis (Fin 2) ℝ EM := e.basisAt b hy
    have hlocalBasis (y : X) (hy : y ∈ U) (i : Fin 2) : (V i y : EM) = B y hy i :=
      e.localFrame_apply_of_mem_baseSet b hy
    have hΔpos (y : X) (hy : y ∈ U) : 0 < Δ y := by
      have H : Δ y = gramDetTwo (B y hy) (G y) := by
        simp only [Δ, a, c, p, hlocalBasis y hy, gramDetTwo]
      rw [H]
      exact gramDetTwo_pos (B y hy) (G y) (g.symm y) (g.pos y)
    have hkne (y : X) (hy : y ∈ U) : k y ≠ 0 := by
      simpa only [k, hlocalBasis y hy] using
        skewForm_nonzero_pair (B y hy) (F y)
          (A.skew y (mem_univ y)) (A.nonzero y (mem_univ y))
    have hr : ContMDiffOn I₂ 𝓘(ℝ) ∞ r U := by
      intro y hy
      have hkat := hk.contMDiffAt (hU.mem_nhds hy)
      have habs : ContMDiffAt I₂ 𝓘(ℝ) ∞ (fun z ↦ |k z|) y := by
        rcases lt_or_gt_of_ne (hkne y hy) with h | h
        · refine hkat.neg.congr_of_eventuallyEq ?_
          filter_upwards [hkat.continuousAt.eventually (gt_mem_nhds h)] with z hz
          exact abs_of_neg hz
        · refine hkat.congr_of_eventuallyEq ?_
          filter_upwards [hkat.continuousAt.eventually (lt_mem_nhds h)] with z hz
          exact abs_of_pos hz
      have hsqrt := (Real.contDiffAt_sqrt (hΔpos y hy).ne').comp_contMDiffAt
        (hΔ.contMDiffAt (hU.mem_nhds hy))
      exact ((hkat.div₀ habs (abs_ne_zero.mpr (hkne y hy))).div₀ hsqrt
        (Real.sqrt_pos.mpr (hΔpos y hy)).ne').contMDiffWithinAt
    have heq (y : X) (hy : y ∈ U) : (J y : EM →L[ℝ] EM) =
        positivePlaneRotation (B y hy) (G y) (F y) :=
      IsPositivePlaneRotation.unique (g.pos y) (hJ y)
        (positivePlaneRotation_spec _ _ _ (g.symm y) (g.pos y)
          (A.skew y (mem_univ y)) (A.nonzero y (mem_univ y)))
    refine (TauCeti.Manifold.contMDiffOn_hom_of_localFrame (n := ∞) (b := b)
      (e := e) (e' := e) (f := id) contMDiffOn_id (fun y hy ↦ ⟨hy,hy⟩)
      (A := J) fun j ↦ ?_).contMDiffAt (hU.mem_nhds hxU)
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
    rcases hj with rfl | rfl
    · refine (hr.smul_section ((hp.neg.smul_section (hV 0)).add_section
        (ha.smul_section (hV 1)))).congr ?_
      intro y hy
      apply congrArg (TotalSpace.mk' (E := TangentSpace I₂) EM y)
      change (J y : EM →L[ℝ] EM) (V 0 y) = _
      refine (congrArg (fun L : EM →L[ℝ] EM ↦ L (V 0 y)) (heq y hy)).trans ?_
      refine (congrArg (fun v : EM ↦ positivePlaneRotation (B y hy) (G y) (F y) v)
        (hlocalBasis y hy 0)).trans ?_
      refine (positivePlaneRotation_basis_zero (B y hy) (G y) (F y)).trans ?_
      change _ = r y • ((-(p y)) • V 0 y + a y • V 1 y)
      simp only [r, Δ, p, a, c, k, gramDetTwo, hlocalBasis y hy]
    · refine (hr.smul_section ((hc.neg.smul_section (hV 0)).add_section
        (hp.smul_section (hV 1)))).congr ?_
      intro y hy
      apply congrArg (TotalSpace.mk' (E := TangentSpace I₂) EM y)
      change (J y : EM →L[ℝ] EM) (V 1 y) = _
      refine (congrArg (fun L : EM →L[ℝ] EM ↦ L (V 1 y)) (heq y hy)).trans ?_
      refine (congrArg (fun v : EM ↦ positivePlaneRotation (B y hy) (G y) (F y) v)
        (hlocalBasis y hy 1)).trans ?_
      refine (positivePlaneRotation_basis_one (B y hy) (G y) (F y)).trans ?_
      change _ = r y • ((-(c y)) • V 0 y + p y • V 1 y)
      simp only [r, Δ, p, a, c, k, gramDetTwo, hlocalBasis y hy]
  have hcompat (x : X) := (hJ x).metric_area_compatible (g.symm x) (g.pos x)
    (A.skew x (mem_univ x))
  have hArea (x : X) (v w : TangentSpace I₂ x) :
      A.form x (J x v) (J x w) = A.form x v w := by
    obtain ⟨hsq, s, hs, hpair⟩ := hJ x
    apply mul_left_cancel₀ hs.ne'
    calc
      s * A.form x (J x v) (J x w) = g.inner x (J x (J x v)) (J x w) := (hpair _ _).symm
      _ = g.inner x (-v) (J x w) :=
        congrArg (fun u : TangentSpace I₂ x ↦ g.inner x u (J x w)) (hsq v)
      _ = -g.inner x (J x w) v := by rw [map_neg, neg_apply, g.symm x v (J x w)]
      _ = -(s * A.form x w v) := congrArg Neg.neg (hpair w v)
      _ = s * A.form x v w := by rw [A.skew x (mem_univ x) w v, mul_neg, neg_neg]
  exact ⟨⟨J, hsJ⟩, fun x ↦ (hJ x).1, fun x ↦ (hcompat x).1, hArea, fun x ↦ (hcompat x).2⟩

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.exists_smoothPositiveSurfaceRotation
