import SurfaceDevelopingLocalDerivatives

noncomputable section

open Filter Set Function
open scoped ContDiff Manifold

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "SB" => (𝓡∂ 2)
local notation "SR" => (𝓘(ℝ, ℝ))

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SB ∞ M]

/-- The flat Laplacian in the two developing directions. -/
def surfaceDevelopingLaplacian (κ : M → E) (f : M → ℝ) (x : M) : ℝ :=
  surfaceDevelopingDualDerivative κ 0 (surfaceDevelopingDualDerivative κ 0 f) x +
    surfaceDevelopingDualDerivative κ 1 (surfaceDevelopingDualDerivative κ 1 f) x

/-- A pair of smooth real Poisson solutions yields the two coupled
transport equations on any open interior region. -/
theorem surfaceDeveloping_transport_of_poisson_pair
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (κ : M → E) (hκ : ContMDiff SB 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv SB 𝓘(ℝ, E) κ x))
    {U : Set M} (hU : IsOpen U) (hUint : U ⊆ (SB).interior M)
    (v w G₁ G₂ : M → ℝ)
    (hv : ContMDiffOn SB SR ∞ v U) (hw : ContMDiffOn SB SR ∞ w U)
    (hPoisson₁ : EqOn (surfaceDevelopingLaplacian κ v) G₁ U)
    (hPoisson₂ : EqOn (surfaceDevelopingLaplacian κ w) G₂ U) :
    ∃ b θ : M → ℝ, ContMDiffOn SB SR ∞ b U ∧ ContMDiffOn SB SR ∞ θ U ∧
      (∀ x ∈ U, surfaceDevelopingDualDerivative κ 0 b x -
        surfaceDevelopingDualDerivative κ 1 θ x = G₁ x) ∧
      (∀ x ∈ U, surfaceDevelopingDualDerivative κ 0 θ x +
        surfaceDevelopingDualDerivative κ 1 b x = G₂ x) := by
  let D := surfaceDevelopingDualDerivative κ
  have hD {f : M → ℝ} (hf : ContMDiffOn SB SR ∞ f U) (k : Fin 2) :
      ContMDiffOn SB SR ∞ (D k f) U :=
    contMDiffOn_surfaceDevelopingDualDerivative c hc hcover κ hκ hImm hU hUint hf k
  have hmf {f : M → ℝ} (hf : ContMDiffOn SB SR ∞ f U) {x : M} (hx : x ∈ U) :
      HasMFDerivAt SB SR f x (mfderiv SB SR f x) :=
    (((hf x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hadd {f g : M → ℝ} (hf : ContMDiffOn SB SR ∞ f U) (hg : ContMDiffOn SB SR ∞ g U)
      (k : Fin 2) {x : M} (hx : x ∈ U) : D k (f + g) x = D k f x + D k g x := by
    simp only [D, surfaceDevelopingDualDerivative, ((hmf hf hx).add (hmf hg hx)).mfderiv]
    rfl
  have hsub {f g : M → ℝ} (hf : ContMDiffOn SB SR ∞ f U) (hg : ContMDiffOn SB SR ∞ g U)
      (k : Fin 2) {x : M} (hx : x ∈ U) : D k (f - g) x = D k f x - D k g x := by
    simp only [D, surfaceDevelopingDualDerivative, ((hmf hf hx).sub (hmf hg hx)).mfderiv]
    rfl
  refine ⟨D 0 v + D 1 w, D 0 w - D 1 v, (hD hv 0).add (hD hw 1),
    (hD hw 0).sub (hD hv 1), ?_, ?_⟩
  · intro x hx
    have hcomm := surfaceDevelopingDualDerivative_commute_on c hc hcover κ hκ hImm hU hUint hw
      0 1 hx
    change D 0 (D 1 w) x = D 1 (D 0 w) x at hcomm
    change D 0 (D 0 v + D 1 w) x - D 1 (D 0 w - D 1 v) x = G₁ x
    rw [hadd (hD hv 0) (hD hw 1) 0 hx, hsub (hD hw 0) (hD hv 1) 1 hx, hcomm,
      ← hPoisson₁ hx]
    change _ = D 0 (D 0 v) x + D 1 (D 1 v) x
    ring
  · intro x hx
    have hcomm := surfaceDevelopingDualDerivative_commute_on c hc hcover κ hκ hImm hU hUint hv
      0 1 hx
    change D 0 (D 1 v) x = D 1 (D 0 v) x at hcomm
    change D 0 (D 0 w - D 1 v) x + D 1 (D 0 v + D 1 w) x = G₂ x
    rw [hsub (hD hw 0) (hD hv 1) 0 hx, hadd (hD hv 0) (hD hw 1) 1 hx, hcomm,
      ← hPoisson₂ hx]
    change _ = D 0 (D 0 w) x + D 1 (D 1 w) x
    ring

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDeveloping_transport_of_poisson_pair
