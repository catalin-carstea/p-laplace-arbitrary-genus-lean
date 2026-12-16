import BoundaryComponentCircleFlow
import BoundaryPositiveFrames
import StandardBoundaryCircle
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

noncomputable section

open Set Function TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "I₁" => 𝓘(ℝ, E₁)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace E₁ N] [IsManifold I₁ ∞ N]

/-- The flow period gives a smooth parametrization by the complex unit circle.
Going once around it in the standard direction traces the field for one period. -/
theorem exists_boundaryComponentParametrization
    (v : (x : N) → TangentSpace I₁ x)
    (hv : ContMDiff I₁ (I₁).tangent ∞ (fun x => (⟨x,v x⟩ : TangentBundle I₁ N)))
    (hn : ∀ x, v x ≠ 0) (x : N) :
    ∃ (p : ℝ) (_ : 0 < p) (e : Circle → N) (Q : ℝ → N),
      Injective e ∧ range e = connectedComponent x ∧ ContMDiff I₁ I₁ ∞ e ∧
      (∀ t : ℝ, e (standardBoundaryCircle t) = Q (p*t)) ∧
      (∀ t, HasMFDerivAt IR I₁ Q t ((1 : ℝ →L[ℝ] ℝ).smulRight (v (Q t)))) := by
  obtain ⟨p,hp,j,Q,hQ,hj,_,hDeriv⟩ := exists_boundaryComponentCircleFlow_of_nowhereZero v hv hn x
  let c : AddCircle p ≃ₜ Circle := AddCircle.homeomorphCircle hp.ne'
  let J := c.symm.trans j
  let e (s : Circle) : N := (J s : N)
  have heinj : Injective e := Subtype.val_injective.comp J.injective
  have heRange : range e = connectedComponent x := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact (J z).property
    · intro hy
      obtain ⟨z,hz⟩ := J.surjective ⟨y,hy⟩
      exact ⟨z,congrArg Subtype.val hz⟩
  have hlink (t : ℝ) : e (Circle.exp (2 * Real.pi / p * t)) = Q t := by
    have hc : c (t : AddCircle p) = Circle.exp (2 * Real.pi / p * t) := by
      rw [show c = AddCircle.homeomorphCircle hp.ne' from rfl,
        AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    rw [← hc]
    change (j (c.symm (c (t : AddCircle p))) : N) = _
    rw [c.symm_apply_apply, hj]
  have hcover : IsLocalDiffeomorph IR I₁ ∞ Circle.exp := by
    intro t
    apply isLocalDiffeomorphAt_of_injective_mfderiv (s := univ)
      contMDiff_circleExp.contMDiffOn isOpen_univ (mem_univ _)
      BoundarylessManifold.isInteriorPoint (by simp)
    · exact injective_mfderiv_circleExp t
    · simp
  refine ⟨p,hp,e,Q,heinj,heRange,?_,?_,hDeriv⟩
  · apply (hcover.contMDiff_comp_iff (I' := I₁) Circle.exp_surjective le_rfl).mp
    have heq : e ∘ Circle.exp = fun t => Q (p/(2*Real.pi)*t) := by
      funext t
      change e (Circle.exp t) = _
      rw [← hlink (p/(2*Real.pi)*t)]
      congr 2
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      field_simp
    rw [heq]
    exact hQ.comp ((contDiff_const.mul contDiff_id).contMDiff)
  · intro t
    unfold standardBoundaryCircle
    rw [← hlink (p*t)]
    congr 2
    field_simp

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_boundaryComponentParametrization
