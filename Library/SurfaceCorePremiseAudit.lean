import SurfaceInverseSplitOriented

/-!
# Audit of the split premises B5a and B5b

Sanity checks for `ConformalRecoveryPremise` (B5a) and `FixedConformalFactorPremise` (B5b).

* `pullbackEq_id`, `conformalPullbackEq_id` : the identity satisfies the pullback and
  conformal pullback identities for `C₁ = C₂ = C`, so the conclusion of B5a is
  satisfiable (`conformalRecovery_conclusion_refl`) and the conclusion of B5b holds
  trivially for `C₁ = C₂` (`fixedConformalFactor_conclusion_refl`).
* `fixedConformalFactorPremise_of_core` : B5b follows from the core premise together with
  `BoundaryFixingConformalRigidity`, the rigidity of boundary-fixing conformal
  automorphisms (identity theorem for holomorphic maps). B5b does not follow from the
  core premise alone without such a rigidity input.
-/

open Set Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

variable {c : ι → RelativelyCompactSurfaceChart M}

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

omit [Fintype ι] in
include hc horient in
/-- The identity pulls every density back to itself. -/
theorem pullbackEq_id (C : SurfaceConductivityDensity c) :
    SurfaceConductivityDensity.PullbackEq c id C C := by
  intro i j x hx hjx hint
  have hov : (c i).coordinates x ∈ (c i).overlapInterior (c j) := ⟨x, ⟨⟨hx, hjx⟩, hint⟩, rfl⟩
  have hJ : surfaceMapJacobian c id i j x =
      euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) ((c i).coordinates x)) := rfl
  have hcc : (c i).coordinateChange (c j) ((c i).coordinates x) = (c j).coordinates x := by
    change (c j).coordinates ((c i).coordinates.symm ((c i).coordinates x)) = _
    rw [(c i).chart.extend_left_inv ((c i).source_subset hx)]
  refine ⟨?_, ?_⟩
  · rw [hJ]
    let a := toSobolevChartFamily c hc horient
    change 0 < ((a.transition i j).jacobianMatrix ((c i).coordinates x)).det
    rw [(a.transition i j).jacobianMatrix_det]
    exact (a.transition i j).jacobianLower_pos.trans_le
      ((a.transition i j).jacobian_bound _ hov)
  · have h := C.change_coordinates i j _ hov
    rw [hcc] at h
    rw [hJ]
    exact h

omit [Fintype ι] in
include hc horient in
/-- The identity pulls every conformal structure back to itself. -/
theorem conformalPullbackEq_id (C : SurfaceConductivityDensity c) :
    SurfaceConductivityDensity.ConformalPullbackEq c id C C :=
  (pullbackEq_id hc horient C).conformal

omit [Fintype ι] in
include hc horient in
/-- **Sanity (B5a).** For `C₁ = C₂` the conclusion of B5a is satisfied by the
identity diffeomorphism. -/
theorem conformalRecovery_conclusion_refl (C : SurfaceConductivityDensity c) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.ConformalPullbackEq c Φ C C :=
  ⟨Diffeomorph.refl (𝓡∂ 2) M ∞, fun _ _ => rfl, conformalPullbackEq_id hc horient C⟩

omit [T2Space M] [Fintype ι] [IsManifold (𝓡∂ 2) ∞ M] in
/-- **Sanity (B5b).** For `C₁ = C₂` the conclusion of B5b holds. -/
theorem fixedConformalFactor_conclusion_refl (C : SurfaceConductivityDensity c) :
    ∀ i (x : M), x ∈ (c i).source → x ∈ (𝓡∂ 2).interior M →
      C.coeff i ((c i).coordinates x) = C.coeff i ((c i).coordinates x) :=
  fun _ _ _ _ => rfl

/-- **Rigidity of boundary-fixing conformal automorphisms.** A smooth diffeomorphism of a
compact connected bordered surface that fixes the boundary pointwise and preserves a
smooth conformal structure is the identity (identity theorem for the holomorphic
automorphism, after Schwarz reflection across the boundary). This is the input that
B5b needs beyond the core premise. The nonempty boundary and connectedness are
essential: a closed torus has conformal translations, and on a disconnected surface a
component without boundary could be moved. -/
def BoundaryFixingConformalRigidity (c : ι → RelativelyCompactSurfaceChart M)
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  (⋃ i, (c i).innerSource) = univ → ((𝓡∂ 2).boundary M).Nonempty →
  ∀ (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M), (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) →
  ∀ C₁ C₂ : SurfaceConductivityDensity c, C₁.IsSmooth c → C₂.IsSmooth c →
    (∀ i (x : M), x ∈ (c i).source → x ∈ (𝓡∂ 2).interior M →
      normalizedDensity (C₁.coeff i ((c i).coordinates x)) =
        normalizedDensity (C₂.coeff i ((c i).coordinates x))) →
    SurfaceConductivityDensity.ConformalPullbackEq c Φ C₁ C₂ → ∀ x, Φ x = x

/-- **B5b from the core premise and conformal rigidity.** The core premise gives a
boundary-fixing `Φ` with `Φ^* C₂ = C₁`; with `N₁ = N₂` it is a conformal automorphism,
so `Φ = id` by rigidity, and then `C₁ = C₂` by comparing with `pullbackEq_id`. -/
theorem fixedConformalFactorPremise_of_core [CompactSpace M] [ConnectedSpace M]
    (core : HenkinSantacesariaCorePremise hc horient)
    (rigid : BoundaryFixingConformalRigidity c) :
    FixedConformalFactorPremise hc horient := by
  intro hinner hbd C₁ C₂ h₁ h₂ hcur hN i x hx hint
  obtain ⟨Φ, hfix, hpull⟩ := core hinner hbd C₁ C₂ h₁ h₂ hcur
  have hid : (Φ : M → M) = id :=
    funext (rigid hinner hbd Φ hfix C₁ C₂ h₁ h₂ hN hpull.conformal)
  rw [hid] at hpull
  have e₂ := (hpull i i x hx hx hint).2
  have e₁ := (pullbackEq_id hc horient C₁ i i x hx hx hint).2
  simp only [id] at e₁ e₂
  rw [e₂, ← e₁]

end PLaplaceGenus

#print axioms PLaplaceGenus.pullbackEq_id
#print axioms PLaplaceGenus.conformalPullbackEq_id
#print axioms PLaplaceGenus.conformalRecovery_conclusion_refl
#print axioms PLaplaceGenus.fixedConformalFactor_conclusion_refl
#print axioms PLaplaceGenus.fixedConformalFactorPremise_of_core
