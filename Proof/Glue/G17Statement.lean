import SurfaceReducedEnergy
import SurfaceBulkProperties
import Topology.SurfaceCapNativeGenus
import SurfaceIntrinsicMetric

/-!
# Theorem 1.7 (`th:genus`), revised statement

Revision of `theorem_1_7` of the draft reference: only the topological part changes.

* `χ(M)` is Tau Ceti's `eulerChar M` (`FiniteCWType` is a `Prop` class, so the Euler
  characteristic does not depend on the witness); the statement asserts that `M` has finite CW
  type.
* `g_top` is Tau Ceti's `surfaceGenus` (half the rank of `H₁(·; ℚ)`) of the closed surface
  `BoundaryCappedSpace capBoundaryInclusion e` obtained by attaching one closed disc along each
  boundary circle, for **every** smooth parametrisation `e` of the boundary circles (one embedded
  circle per boundary component, the components covering `∂M`).
-/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

/-- **Theorem 1.7** (revised topological formulation). -/
def Theorem17Statement
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {κ : Type} [Fintype κ] (γ : κ → ℝ → M) (dens : κ → ℝ → ℝ) : Prop :=
    let A := toSobolevChartFamily c hc horient
    let V := SobolevChartFamily.compatibleSubmodule (p := p) A hpTop
    let T := surfaceBoundaryTraceL c hc horient hp hpTop
    let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
    let E := surfaceReducedEnergy hp hpTop c hc horient g₀ σ ρ hρ
    let bulk := surfaceBulk hpTop c hc horient g₀ σ ρ hρ
    let Smooth : (M → ℝ) → Prop := fun F => ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F
    let Represents : V → (M → ℝ) → Prop := fun z F =>
      ∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[A.chartMeasure i] F ∘ (c i).coordinates.symm
    let CurrentDensity : (M → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J =>
      (∀ k, Continuous (J k)) ∧ (∀ k t, J k (t + 1) = J k t) ∧
      ∃ zF : V, Represents zF F ∧ ∀ (K : M → ℝ) (zK : V), Smooth K → Represents zK K →
        fderiv ℝ E (T zF) (T zK) = ∑ k, ∫ t in (0 : ℝ)..1, K (γ k t) * J k t * dens k t
    let tangential : (M → ℝ) → κ → ℝ → ℝ := fun F k t => deriv (fun s => F (γ k s)) t / dens k t
    let Defined : (M → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J =>
      ∀ k t, (J k t, tangential F k t) ≠ (0, 0)
    let ArgumentLift : (M → ℝ) → (κ → ℝ → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J θ =>
      ∀ k, Continuous (θ k) ∧ ∀ t,
        (⟨J k t, tangential F k t⟩ : ℂ) =
          (‖(⟨J k t, tangential F k t⟩ : ℂ)‖ : ℂ) * Complex.exp ((θ k t : ℂ) * Complex.I)
    let wind : (κ → ℝ → ℝ) → ℝ := fun θ => ∑ k, (θ k 1 - θ k 0) / (2 * Real.pi)
    let Noncritical : (M → ℝ) → Prop := fun F =>
      ∃ (zF u : V) (U : M → ℝ), Represents zF F ∧ T u = T zF ∧
        (∀ w : V, T w = T zF → bulk u ≤ bulk w) ∧
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 U ∧ (∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) U x ≠ 0) ∧
        Represents u U
    ∃ hCW : FiniteCWType M,
    let χ : ℤ := @eulerChar M _ hCW
    (∀ F, Smooth F → ∃! J, CurrentDensity F J) ∧
    (∃ F J θ, Smooth F ∧ CurrentDensity F J ∧ Defined F J ∧ ArgumentLift F J θ ∧
      wind θ = -χ) ∧
    (∀ F J θ, Smooth F → CurrentDensity F J → Defined F J → ArgumentLift F J θ →
      wind θ ≤ -χ ∧ (wind θ = -χ ↔ Noncritical F)) ∧
    (∀ F J, Smooth F → CurrentDensity F J → Noncritical F → Defined F J) ∧
    ∀ e : ConnectedComponents ((𝓡∂ 2).boundary M) → C(Circle, (𝓡∂ 2).boundary M),
      (∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i)) → (∀ i, Injective (e i)) →
      Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) → (⋃ i, range (e i)) = univ →
      -χ = 2 * (surfaceGenus (BoundaryCappedSpace SurfaceExtension.capBoundaryInclusion e) : ℤ) +
        Fintype.card κ - 2

end PLaplaceGenus
