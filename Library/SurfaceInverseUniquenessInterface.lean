import SurfaceHalfPlaneResponse
import SurfaceBoundaryFluxUniqueness

/-!
# Theorem A.1: interface for linear anisotropic inverse uniqueness

This module states the inverse direction of Theorem A.1 (`th:HS`) of the
manuscript *The inverse boundary value problem for the p-Laplacian on bordered
surfaces of arbitrary genus* on the existing surface chart interface.

* `SurfaceConductivityDensity.IsSmooth` : smooth chart coefficients up to the
  closed chart cores.
* `SurfaceConductivityDensity.PullbackEq Φ C₁ C₂` : in positive coordinates for
  `y = Φ x`, the chart Jacobian `J` of `Φ` has positive determinant and
  `C₂(y) = (det J)⁻¹ • J C₁(x) Jᵀ`, i.e. `Φ^* C₂ = C₁` (`eq:push`).
* `SameWeakLinearDN C₁ C₂` : the two weak linear Dirichlet-to-Neumann maps of
  `eq:linDN` coincide, in the form used by
  `surfaceDensity_boundary_det_eq_of_weakDN`.
* `SameBoundaryCurrents C₁ C₂` : the Henkin–Santacesaria hypothesis. For every
  boundary datum whose two harmonic lifts have gradients continuous up to the
  closed chart cores, the normal current densities agree on every inner
  boundary window.

`theorem_A1_inverse_of_core` is the conditional caller. It assembles the
inverse direction from two named premises.

1. `SameBoundaryCurrentsOfWeakDNPremise` : weak DN equality gives equal
   boundary currents. This is the first reusable lemma; it should follow from
   checked results (see its docstring).
2. `HenkinSantacesariaCorePremise` : Henkin–Santacesaria Corollary 1.2 on the
   fixed bordered surface, including the elliptic boundary regularity that
   produces continuous gradient representatives for smooth data and the smooth
   upgrade of the recovered `C³` map.

The premises are `Prop`-valued definitions, so this module has no `sorry`.
The caller checks that the two premises compose to the A.1 inverse statement.
-/

open Set MeasureTheory TopologicalSpace Matrix TauCeti
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem a1_two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private theorem a1_one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (c : ι → RelativelyCompactSurfaceChart M)

/-- Smooth chart coefficients up to the closed chart cores. -/
def SurfaceConductivityDensity.IsSmooth (C : SurfaceConductivityDensity c) : Prop :=
  ∀ i k l, ContDiffOn ℝ ∞ (fun x => C.coeff i x k l) (c i).coordinateClosure

/-- The Jacobian matrix of a self-map `Φ`, read from chart `i` at `x` into
chart `j` at `Φ x`. -/
def surfaceMapJacobian (Φ : M → M) (i j : ι) (x : M) : Mat₂ :=
  euclideanJacobian (fderiv ℝ ((c j).coordinates ∘ Φ ∘ (c i).coordinates.symm)
    ((c i).coordinates x))

/-- `Φ` preserves orientation and `Φ^* C₂ = C₁`: in positive coordinates for
`y = Φ x`, pushforward divides `DΦ C₁ DΦᵀ` by `det DΦ`. Interior points
suffice, since both sides are continuous up to the boundary. -/
def SurfaceConductivityDensity.PullbackEq (Φ : M → M)
    (C₁ C₂ : SurfaceConductivityDensity c) : Prop :=
  ∀ i j (x : M), x ∈ (c i).source → Φ x ∈ (c j).source → x ∈ (𝓡∂ 2).interior M →
    0 < (surfaceMapJacobian c Φ i j x).det ∧
    C₂.coeff j ((c j).coordinates (Φ x)) =
      (surfaceMapJacobian c Φ i j x).det⁻¹ •
        (surfaceMapJacobian c Φ i j x * C₁.coeff i ((c i).coordinates x) *
          (surfaceMapJacobian c Φ i j x)ᵀ)

variable {c}
variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a a1_two_ne_top
local notation "X" => BoundaryTraceSpace (p := 2) c hc
local notation "T" => surfaceBoundaryTraceL c hc horient (p := (2 : ℝ≥0∞)) a1_one_lt_two a1_two_ne_top

/-- Equality of the weak linear Dirichlet-to-Neumann maps (`eq:linDN`): one
bounded bilinear response `Λ` is the weak flux pairing of the harmonic lifts
for both densities. -/
def SameWeakLinearDN (C₁ C₂ : SurfaceConductivityDensity c) : Prop :=
  ∃ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (_ : ρ.IsSubordinate (fun i => (c i).source))
    (H₁ H₂ : X →L[ℝ] V) (Λ : X →L[ℝ] X →L[ℝ] ℝ),
    (∀ f, T (H₁ f) = f) ∧ (∀ f, T (H₂ f) = f) ∧
    (∀ f (w : V), Λ f (T w) = surfaceDensityFlux hc horient C₁ ρ (H₁ f).val w.val) ∧
    (∀ f (w : V), Λ f (T w) = surfaceDensityFlux hc horient C₂ ρ (H₂ f).val w.val)

/-- The Henkin–Santacesaria boundary-current hypothesis. Whenever weak
solutions `u₁, u₂` with the same trace have gradients represented by covector
fields continuous up to a closed chart core, their normal current densities
`(Cₖ vₖ)₀` agree on the inner boundary window of that chart. -/
def SameBoundaryCurrents (C₁ C₂ : SurfaceConductivityDensity c) : Prop :=
  ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ), ρ.IsSubordinate (fun i => (c i).source) →
  ∀ u₁ u₂ : V, T u₁ = T u₂ →
    (∀ w : V, T w = 0 → surfaceDensityFlux hc horient C₁ ρ u₁.val w.val = 0) →
    (∀ w : V, T w = 0 → surfaceDensityFlux hc horient C₂ ρ u₂.val w.val = 0) →
    ∀ (j : ι) (v₁ v₂ : ChartPlane → Covector),
      (∀ᵐ q ∂(a).chartMeasure j, WithLp.ofLp (W1p.gradient (u₁.val j) q) = v₁ q) →
      (∀ᵐ q ∂(a).chartMeasure j, WithLp.ofLp (W1p.gradient (u₂.val j) q) = v₂ q) →
      ContinuousOn v₁ (c j).coordinateClosure → ContinuousOn v₂ (c j).coordinateClosure →
      ∀ y ∈ (c j).innerBoundaryWindow,
        (C₁.coeff j (chartProductCoordinates.symm (0, y)) *ᵥ
            v₁ (chartProductCoordinates.symm (0, y))) 0 =
          (C₂.coeff j (chartProductCoordinates.symm (0, y)) *ᵥ
            v₂ (chartProductCoordinates.symm (0, y))) 0

/-- **First reusable lemma (open).** Equal weak linear DN maps give equal
boundary currents. Intended proof: uniqueness of the weak solution in its
trace fiber identifies `uₖ` with `Hₖ (T uₖ)`; `surfaceDensityFlux_eq_quadraticMetricFlux`
rewrites both fluxes in metric form; then
`surfaceBoundaryCurrent_eq_normalComponent_on_innerWindow` gives the normal
components. Caller: `theorem_A1_inverse_of_core`. -/
def SameBoundaryCurrentsOfWeakDNPremise : Prop :=
  ∀ C₁ C₂ : SurfaceConductivityDensity c,
    SameWeakLinearDN hc horient C₁ C₂ → SameBoundaryCurrents hc horient C₁ C₂

/-- **Core premise.** Henkin–Santacesaria Corollary 1.2 on the fixed bordered
surface, together with the smooth upgrade of the recovered map. -/
def HenkinSantacesariaCorePremise [CompactSpace M] [ConnectedSpace M] : Prop :=
  (⋃ i, (c i).innerSource) = univ → ((𝓡∂ 2).boundary M).Nonempty →
  ∀ C₁ C₂ : SurfaceConductivityDensity c, C₁.IsSmooth c → C₂.IsSmooth c →
    SameBoundaryCurrents hc horient C₁ C₂ →
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂

/-- **Conditional caller.** The inverse direction of Theorem A.1 from the
boundary-current lemma and the core premise. -/
theorem theorem_A1_inverse_of_core [CompactSpace M] [ConnectedSpace M]
    (currents : SameBoundaryCurrentsOfWeakDNPremise hc horient)
    (core : HenkinSantacesariaCorePremise hc horient)
    (hinner : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ :=
  core hinner hbd C₁ C₂ h₁ h₂ (currents C₁ C₂ hDN)

end PLaplaceGenus

#print axioms PLaplaceGenus.theorem_A1_inverse_of_core
