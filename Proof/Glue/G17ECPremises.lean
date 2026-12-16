import Proof.Glue.G17ECEndpoint
import Proof.Glue.G17Decompose

/-!
# Endpoint clauses for Theorem 1.7: the four remaining geometric premises

`G17ECCore.analyticClauses_of_canonical` turns the canonical measured maximum into the analytic
clauses, given facts relating the endpoint's boundary data to the user's curves `γ`.  The facts
are stated here as closed propositions:

* `CoOrient17`: two admissible covering oriented families in which one smooth immersion `k` has
  positive Jacobian on the chart domains are co-oriented;
* `BoundaryMeasure17`: a boundary measure `μ` that every positive circle family reads with a
  continuous positive density, and whose integrals are `∑ k ∫₀¹ f (γ k t) dens k t dt`;
* `CurrentUniqueness17`: a continuous periodic current on the curves is determined by its
  pairings with smooth boundary tests;
* `Reparam17`: every boundary circle family `e` is a `C¹` reparametrisation of the curves.
-/

noncomputable section

open Set Filter Function MeasureTheory TopologicalSpace TauCeti Bundle
open scoped Manifold ContDiff ENNReal NNReal Topology

set_option autoImplicit false

namespace PLaplaceGenus.EndpointClauses17

open RelativelyCompactSurfaceChart Transport17

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "IA" => 𝓡 2
local notation "IB" => 𝓡 1
local notation "IR" => 𝓘(ℝ, ℝ)

/-- **Co-orientation.** -/
def CoOrient17 : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold HS ∞ M]
    {ι ι' : Type} (c : ι → RelativelyCompactSurfaceChart M) (c' : ι' → RelativelyCompactSurfaceChart M)
    (_hc : ∀ i, (c i).chart ∈ atlas H M) (_hc' : ∀ i, (c' i).chart ∈ atlas H M)
    (_ho : OrientedFamily c) (_ho' : OrientedFamily c')
    (_hcover : (⋃ i, (c i).innerSource) = univ) (_hcover' : (⋃ i, (c' i).innerSource) = univ)
    (k : M → E) (_hk : ContMDiff HS IA ∞ k) (_hImm : ∀ x, Injective (mfderiv HS IA k x))
    (_hRef : ∀ i q, q ∈ (c i).domain → 0 < (fderiv ℝ (k ∘ (c i).coordinates.symm) q).det)
    (_hRef' : ∀ i q, q ∈ (c' i).domain → 0 < (fderiv ℝ (k ∘ (c' i).coordinates.symm) q).det),
    OrientedFamily (Sum.elim c' c)

/-- The hypotheses on the boundary curves of Theorem 1.7, as used by the premises below. -/
def CurveHyp {M : Type} [TopologicalSpace M] [ChartedSpace H M] {ι κ : Type}
    (c : ι → RelativelyCompactSurfaceChart M) (γ : κ → ℝ → M) (dens : κ → ℝ → ℝ) : Prop :=
  (∀ k, ContMDiff IR HS ∞ (γ k)) ∧ (∀ k t, γ k (t + 1) = γ k t) ∧
    (∀ k k' t t', γ k t = γ k' t' → k = k' ∧ ∃ n : ℤ, t' = t + n) ∧
    (∀ y ∈ (HS).boundary M, ∃ k t, γ k t = y) ∧
    (∀ k t i, γ k t ∈ (c i).source → deriv (fun s => (c i).coordinates (γ k s) 1) t < 0) ∧
    (∀ k, ContDiff ℝ ∞ (dens k)) ∧ (∀ k t, dens k (t + 1) = dens k t) ∧ (∀ k t, 0 < dens k t)

/-- **The boundary measure of the curves.** -/
def BoundaryMeasure17 : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold HS ∞ M] [MeasurableSpace ↥((HS).boundary M)] [BorelSpace ↥((HS).boundary M)]
    {ι κ : Type} [Fintype κ] (c : ι → RelativelyCompactSurfaceChart M)
    (_hc : ∀ i, (c i).chart ∈ atlas H M) (_hcover : (⋃ i, (c i).innerSource) = univ)
    (γ : κ → ℝ → M) (dens : κ → ℝ → ℝ) (_hyp : CurveHyp c γ dens)
    (hγboundary : ∀ k t, γ k t ∈ (HS).boundary M),
    letI : IsManifold IB ∞ ((HS).boundary M) := isManifold_boundary M
    ∃ μ : Measure ↥((HS).boundary M),
      (∀ (_finite : Fintype (ConnectedComponents ↥((HS).boundary M)))
        (e : ConnectedComponents ↥((HS).boundary M) → C(Circle, ↥((HS).boundary M))),
        (∀ i, IsLocalDiffeomorph IB IB ∞ (e i)) →
        (∀ i, Injective (e i)) → Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) →
        (⋃ i, range (e i)) = univ →
        ∃ density : ConnectedComponents ↥((HS).boundary M) → Circle → ℝ≥0,
          (∀ i, Continuous (density i)) ∧ (∀ i z, 0 < density i z) ∧
          circleComponentMeasuredBoundary (fun i => e i) density = μ) ∧
      ∀ f : C(↥((HS).boundary M), ℝ), ∫ y, f y ∂μ =
        ∑ k, ∫ t in (0 : ℝ)..1, f ⟨γ k t, hγboundary k t⟩ * dens k t

/-- **Uniqueness of the current density.** -/
def CurrentUniqueness17 : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold HS ∞ M]
    {ι κ : Type} [Fintype κ] (c : ι → RelativelyCompactSurfaceChart M)
    (_hc : ∀ i, (c i).chart ∈ atlas H M) (_hcover : (⋃ i, (c i).innerSource) = univ)
    (γ : κ → ℝ → M) (dens : κ → ℝ → ℝ) (_hyp : CurveHyp c γ dens)
    (hγboundary : ∀ k t, γ k t ∈ (HS).boundary M),
    letI : IsManifold IB ∞ ((HS).boundary M) := isManifold_boundary M
    ∀ J₁ J₂ : κ → ℝ → ℝ, (∀ k, Continuous (J₁ k)) → (∀ k, Continuous (J₂ k)) →
      (∀ k t, J₁ k (t + 1) = J₁ k t) → (∀ k t, J₂ k (t + 1) = J₂ k t) →
      (∀ φ : C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯,
        ∑ k, ∫ t in (0 : ℝ)..1, φ ⟨γ k t, hγboundary k t⟩ * J₁ k t * dens k t =
          ∑ k, ∫ t in (0 : ℝ)..1, φ ⟨γ k t, hγboundary k t⟩ * J₂ k t * dens k t) → J₁ = J₂

/-- **The circle families reparametrise the curves.** -/
def Reparam17 : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold HS ∞ M]
    {ι κ : Type} [Fintype κ] (c : ι → RelativelyCompactSurfaceChart M)
    (_hc : ∀ i, (c i).chart ∈ atlas H M) (_hcover : (⋃ i, (c i).innerSource) = univ)
    (γ : κ → ℝ → M) (dens : κ → ℝ → ℝ) (_hyp : CurveHyp c γ dens)
    (hγboundary : ∀ k t, γ k t ∈ (HS).boundary M),
    letI : IsManifold IB ∞ ((HS).boundary M) := isManifold_boundary M
    ∀ (_ : Fintype (ConnectedComponents ↥((HS).boundary M)))
      (e : ConnectedComponents ↥((HS).boundary M) → C(Circle, ↥((HS).boundary M))),
      (∀ i, IsLocalDiffeomorph IB IB ∞ (e i)) →
      (∀ i, Injective (e i)) → Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) →
      (⋃ i, range (e i)) = univ →
      ∃ τ : κ ≃ ConnectedComponents ↥((HS).boundary M), ∀ k, ∃ (φ φ' : ℝ → ℝ) (ε : ℝ),
        (ε = 1 ∨ ε = -1) ∧ (∀ t, φ (t + 1) = φ t + ε) ∧ (∀ t, HasDerivAt φ (φ' t) t) ∧
        Continuous φ' ∧ (∀ t, 0 < ε * φ' t) ∧
        ∀ t, (⟨γ k t, hγboundary k t⟩ : ↥((HS).boundary M)) = e (τ k) (standardBoundaryCircle (φ t))

end PLaplaceGenus.EndpointClauses17
