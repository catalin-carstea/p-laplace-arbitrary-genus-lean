import SurfaceDevelopingPoisson

noncomputable section

open Filter Set Function TauCeti
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "SB" => (𝓡∂ 2)
local notation "SR" => (𝓘(ℝ, ℝ))

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SB ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (root : ι) (hroot : (c root).center.val 0 = 0)
  (ρ : SmoothPartitionOfUnity ι SB M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
  (κ : M → E) (hκ : ContMDiff SB 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv SB 𝓘(ℝ, E) κ x))
  (hdet : ∀ i q, q ∈ (c i).domain →
    0 < (euclideanJacobian (fderiv ℝ (κ ∘ (c i).coordinates.symm) q)).det)

include hc horient hcover hroot hρ hκ hImm hdet in
/-- The two coupled transport equations have a smooth interior solution for
any pair of smooth real sources. -/
theorem exists_surfaceDevelopingTransport_interior
    (G₁ G₂ : M → ℝ) (hG₁ : ContMDiff SB SR ∞ G₁) (hG₂ : ContMDiff SB SR ∞ G₂) :
    ∃ b θ : M → ℝ, ContMDiffOn SB SR ∞ b ((SB).interior M) ∧
      ContMDiffOn SB SR ∞ θ ((SB).interior M) ∧
      (∀ x ∈ (SB).interior M, surfaceDevelopingDualDerivative κ 0 b x -
        surfaceDevelopingDualDerivative κ 1 θ x = G₁ x) ∧
      (∀ x ∈ (SB).interior M, surfaceDevelopingDualDerivative κ 0 θ x +
        surfaceDevelopingDualDerivative κ 1 b x = G₂ x) := by
  obtain ⟨v, hv, hLv⟩ := exists_surfaceDevelopingPoisson_interior c hc horient hcover
    root hroot ρ hρ κ hκ hImm hdet G₁ hG₁
  obtain ⟨w, hw, hLw⟩ := exists_surfaceDevelopingPoisson_interior c hc horient hcover
    root hroot ρ hρ κ hκ hImm hdet G₂ hG₂
  exact surfaceDeveloping_transport_of_poisson_pair c hc hcover κ hκ hImm
    ((SB).isOpen_interior (n := ∞) (by simp)) Subset.rfl v w G₁ G₂ hv hw hLv hLw

include hc horient hcover hroot hρ hκ hImm hdet in
/-- Interior forcing defined only on a neighborhood of a closed set can
be used for a transport step on that closed set. -/
theorem exists_surfaceDevelopingTransport_on_closed_subset
    {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (G₁ G₂ : M → ℝ) (hG₁ : ContMDiffOn SB SR ∞ G₁ U) (hG₂ : ContMDiffOn SB SR ∞ G₂ U) :
    ∃ b θ : M → ℝ, ContMDiffOn SB SR ∞ b ((SB).interior M) ∧
      ContMDiffOn SB SR ∞ θ ((SB).interior M) ∧
      (∀ x ∈ K ∩ (SB).interior M, surfaceDevelopingDualDerivative κ 0 b x -
        surfaceDevelopingDualDerivative κ 1 θ x = G₁ x) ∧
      (∀ x ∈ K ∩ (SB).interior M, surfaceDevelopingDualDerivative κ 0 θ x +
        surfaceDevelopingDualDerivative κ 1 b x = G₂ x) := by
  obtain ⟨F₁, hF₁⟩ := exists_surfaceCompactSmoothTest_eq_near_closed hU hK hKU hG₁
  obtain ⟨F₂, hF₂⟩ := exists_surfaceCompactSmoothTest_eq_near_closed hU hK hKU hG₂
  obtain ⟨b, θ, hb, hθ, hP₁, hP₂⟩ := exists_surfaceDevelopingTransport_interior
    c hc horient hcover root hroot ρ hρ κ hκ hImm hdet F₁.val F₂.val F₁.property.1 F₂.property.1
  exact ⟨b, θ, hb, hθ, fun x hx => (hP₁ x hx.2).trans (hF₁.self_of_nhdsSet hx.1),
    fun x hx => (hP₂ x hx.2).trans (hF₂.self_of_nhdsSet hx.1)⟩

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceDevelopingTransport_interior
#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceDevelopingTransport_on_closed_subset
