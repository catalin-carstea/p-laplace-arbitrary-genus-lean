import BoundaryComponentParametrization
import OrientedBoundaryField
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
open Set Function TauCeti
open scoped Manifold ContDiff
namespace PLaplaceGenus

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "I₁" => 𝓘(ℝ, E₁)

variable {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace E₁ N] [IsManifold I₁ ∞ N]

private theorem exists_smoothPositiveBoundaryComponentParametrization
    (o : Manifold.Orientation I₁ N (Fin 1)) (x : N) :
    ∃ e : Circle → N, Injective e ∧ range e = connectedComponent x ∧
      ContMDiff I₁ I₁ ∞ e ∧
      ∀ y : E₁, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation o
        (fun z : E₁ => e (standardBoundaryCircle (surfaceBoundaryCoordinate z))) y := by
  obtain ⟨v,hv,hn,hpos⟩ := exists_positive_boundaryTangentField o
  obtain ⟨p,hp,e,Q,heinj,heRange,he,hQ,hDeriv⟩ :=
    exists_boundaryComponentParametrization v hv hn x
  refine ⟨e,heinj,heRange,he,fun y => ?_⟩
  let B : E₁ →L[ℝ] ℝ := p • surfaceBoundaryCoordinate.toContinuousLinearMap
  let f (z : E₁) := e (standardBoundaryCircle (surfaceBoundaryCoordinate z))
  have hfEq : f = Q ∘ B := funext fun z => hQ (surfaceBoundaryCoordinate z)
  let D : E₁ →L[ℝ] E₁ := ((1 : ℝ →L[ℝ] ℝ).smulRight (v (Q (B y)))).comp B
  have hD : HasMFDerivAt I₁ I₁ f y D := by
    rw [hfEq]
    exact (hDeriv (B y)).comp y B.hasMFDerivAt
  have hinj : Injective D := by
    intro u w heq
    have he : B u • v (Q (B y)) = B w • v (Q (B y)) := heq
    have hb : B u = B w := by
      by_contra hne
      exact smul_ne_zero (sub_ne_zero.mpr hne) (hn (Q (B y)))
        (by rw [sub_smul, he, sub_self])
    exact surfaceBoundaryCoordinate.injective (mul_left_cancel₀ hp.ne' hb)
  let L : E₁ ≃L[ℝ] TangentSpace I₁ (f y) :=
    (LinearMap.linearEquivOfInjective D.toLinearMap hinj rfl).toContinuousLinearEquiv
  have hL : L.toContinuousLinearMap = mfderiv I₁ I₁ f y := by
    rw [hD.mfderiv]; rfl
  apply (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq _ _ f y L hL).mpr
  rw [standardBoundaryModelOrientation, Manifold.Orientation.orientationAt_model]
  change Orientation.map (Fin 1) L.toLinearEquiv surfaceBoundaryBasis.orientation = _
  rw [← Module.Basis.orientation_map]
  apply hpos (f y) (surfaceBoundaryBasis.map L.toLinearEquiv) p hp
  have hunit : surfaceBoundaryCoordinate (surfaceBoundaryBasis 0) = 1 :=
    (Module.Basis.equiv_apply ..).trans (by simp)
  change B (surfaceBoundaryBasis 0) • v (Q (B y)) = p • v (f y)
  rw [congrFun hfEq y]
  simp [B,hunit]

/-- The oriented boundary is covered by finitely many disjoint,
positively parametrized circles. -/
theorem exists_smooth_positive_boundaryComponentParametrizations
    (o : Manifold.Orientation I₁ N (Fin 1)) :
    ∃ (_ : Fintype (ConnectedComponents N)) (e : ConnectedComponents N → Circle → N),
      (∀ i, Injective (e i)) ∧ Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) ∧
      (⋃ i, range (e i)) = univ ∧ (∀ i, ContMDiff I₁ I₁ ∞ (e i)) ∧
      ∀ i y, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation o
        (fun z : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate z))) y := by
  classical
  let _ : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace E₁ N
  choose x hx using (ConnectedComponents.surjective_coe (α := N))
  choose e he hRange hSmooth hPos using fun i : ConnectedComponents N =>
    exists_smoothPositiveBoundaryComponentParametrization o (x i)
  refine ⟨Fintype.ofFinite _,e,he,?_,?_,hSmooth,hPos⟩
  · intro i j hij
    rw [hRange i,hRange j]
    apply connectedComponent_disjoint
    intro hz
    exact hij ((hx i).symm.trans ((ConnectedComponents.coe_eq_coe.mpr hz).trans (hx j)))
  · refine eq_univ_of_forall fun y => ?_
    let i : ConnectedComponents N := y
    have hi : (x i : ConnectedComponents N) = y := hx i
    exact mem_iUnion.mpr ⟨i, (hRange i).symm ▸
      ((ConnectedComponents.coe_eq_coe'.mp hi.symm) : y ∈ connectedComponent (x i))⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_smooth_positive_boundaryComponentParametrizations
