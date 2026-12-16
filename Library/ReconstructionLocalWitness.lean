import ReconstructionCallers
import WolffIntrinsicAmbientVariationalSolution

/-!
# The witness premise of the reconstruction from a conformal phase

`ReconstructionNoncriticalWitnessPremise` (Theorem 1.2 input of Theorem 1.1) follows from the
checked local caller `Data.exists_intrinsicAmbientVariationalSolution` with unit weight. Its
inputs are a conformal phase `(U, κ, logFactor)` on a neighbourhood of the front of the collar
double, a positive developing Jacobian in the original charts, and the exact conformal identity
for the smooth metric on `M`.
-/

noncomputable section

set_option cleanup.letToHave false

open Bundle Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff ENNReal Manifold

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart SurfaceExtension
local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Boundary M)] [ConnectedSpace M] [Fintype ι]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas H M)
  (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

set_option maxHeartbeats 5400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option backward.isDefEq.respectTransparency false in
/-- **`ReconstructionNoncriticalWitnessPremise` from a conformal phase.** -/
theorem reconstructionNoncriticalWitnessPremise_of_conformalPhase
    (hCover : (⋃ i, (c i).innerSource) = univ)
    (d : Data M) (U : Opens d.Space) (hU : range d.inclusion ⊆ U)
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ) (hImm : ∀ y, Injective (mfderiv IA IA κ y))
    (logFactor : U → ℝ) (hlogFactor : ContMDiff IA IR ∞ logFactor)
    (gM : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    (hJac : ∀ i q, q ∈ (c i).domain → 0 < (surfaceDevelopingJacobian
      (κ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)) (c i) q).det)
    (hConf : ∀ x (v w : TangentSpace HS x), gM.toContinuousRiemannianMetric.inner x v w =
      Real.exp (2 * logFactor ⟨d.inclusion x, hU (mem_range_self x)⟩) *
        @inner ℝ E _
          (mfderiv HS IA (κ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)) x v)
          (mfderiv HS IA (κ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)) x w)) :
    ReconstructionNoncriticalWitnessPremise hc ho hp hpTop gM.toContinuousRiemannianMetric := by
  intro ρ hρ
  have h := Data.exists_intrinsicAmbientVariationalSolution d hp hpTop U hU κ hκ hImm logFactor
    hlogFactor (fun _ => 1) contMDiff_const (fun _ => zero_lt_one) c hc ho hCover gM ρ hρ
    hJac hConf
  obtain ⟨-, -, -, -, -, -, -, W, -, u, hW, -, -, -, -, v, hf, hnc, hval, -, -, hweak⟩ := h
  refine ⟨v, u ∘ fun x : M => (⟨d.inclusion x, hW (mem_range_self x)⟩ : W), ?_, hweak,
    hf.of_le (by simp), hnc, hval⟩
  exact (mem_smoothSurfaceTraceSubmodule c hc ho hpTop hp _).mpr ⟨v, ⟨_, hf, hval⟩, rfl⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionNoncriticalWitnessPremise_of_conformalPhase
