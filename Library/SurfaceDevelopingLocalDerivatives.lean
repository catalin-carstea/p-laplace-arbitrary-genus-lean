import SurfaceDevelopingDualCommute
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section

open Filter Set Function
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "SB" => (𝓡∂ 2)
local notation "I₀" => (𝓘(ℝ, ℝ))

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SB ∞ M]

/-- Cut off a smooth function on an open set while preserving its values
in a neighborhood of a closed subset. -/
theorem exists_surfaceCompactSmoothTest_eq_near_closed {U K : Set M} (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U)
    {f : M → ℝ} (hf : ContMDiffOn SB I₀ ∞ f U) :
    ∃ g : SurfaceCompactSmoothTests U, g.val =ᶠ[𝓝ˢ K] f := by
  have hdis : Disjoint Uᶜ K := by
    rw [disjoint_right]
    exact fun _ hy hk => hk (hKU hy)
  obtain ⟨χ, hzero, hone, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed SB
    hU.isClosed_compl hK hdis (n := ⊤)
  let g (y : M) := χ y * f y
  have hvanish (y : M) (hy : y ∉ U) : g =ᶠ[𝓝 y] 0 := by
    filter_upwards [hzero.filter_mono (nhds_le_nhdsSet (show y ∈ Uᶜ from hy))] with z hz
    simp [g, hz]
  have hg : ContMDiff SB I₀ ∞ g := by
    intro y
    by_cases hy : y ∈ U
    · exact (χ.contMDiff y).mul ((hf y hy).contMDiffAt (hU.mem_nhds hy))
    · exact contMDiffAt_const.congr_of_eventuallyEq (hvanish y hy)
  have hsup : tsupport g ⊆ U := by
    intro y hy
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hvanish y hn)) hy
  refine ⟨⟨g, hg, HasCompactSupport.of_compactSpace g, hsup⟩, ?_⟩
  filter_upwards [hone] with y hy
  change χ y * f y = f y
  rw [hy, one_mul]

/-- A compactly supported smooth representative of an interior germ. -/
theorem exists_surfaceCompactSmoothTest_eventuallyEq {U : Set M} (hU : IsOpen U)
    {f : M → ℝ} (hf : ContMDiffOn SB I₀ ∞ f U) {x : M} (hx : x ∈ U) :
    ∃ g : SurfaceCompactSmoothTests U, g.val =ᶠ[𝓝 x] f := by
  simpa only [nhdsSet_singleton] using
    exists_surfaceCompactSmoothTest_eq_near_closed hU isClosed_singleton (singleton_subset_iff.mpr hx) hf

omit [T2Space M] [CompactSpace M] [IsManifold SB ∞ M] in
theorem surfaceDevelopingDualDerivative_eventuallyEq {f g : M → ℝ} {x : M}
    (h : f =ᶠ[𝓝 x] g) (κ : M → E) (k : Fin 2) :
    surfaceDevelopingDualDerivative κ k f =ᶠ[𝓝 x] surfaceDevelopingDualDerivative κ k g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  simp only [surfaceDevelopingDualDerivative, hy.mfderiv_eq (I := SB) (I' := I₀)]
  rfl

variable (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (hcovers : (⋃ i, (c i).innerSource) = univ)
  (κ : M → E) (hκ : ContMDiff SB 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv SB 𝓘(ℝ, E) κ x))
  {U : Set M} (hU : IsOpen U) (hUint : U ⊆ (SB).interior M)

include hc hcovers hκ hImm hU hUint
/-- Developing derivatives preserve smoothness on any open interior region. -/
theorem contMDiffOn_surfaceDevelopingDualDerivative {f : M → ℝ}
    (hf : ContMDiffOn SB I₀ ∞ f U) (k : Fin 2) :
    ContMDiffOn SB I₀ ∞ (surfaceDevelopingDualDerivative κ k f) U := by
  intro x hx
  obtain ⟨g, hg⟩ := exists_surfaceCompactSmoothTest_eventuallyEq hU hf hx
  have hDg := contMDiff_surfaceDevelopingDualDerivative_of_tsupport_interior
    c hc hcovers κ hκ hImm g.property.1 (g.property.2.2.trans hUint) k
  exact ((hDg x).congr_of_eventuallyEq
    (surfaceDevelopingDualDerivative_eventuallyEq hg κ k).symm).contMDiffWithinAt

/-- The two coframe derivatives commute on smooth germs throughout the interior. -/
theorem surfaceDevelopingDualDerivative_commute_on {f : M → ℝ}
    (hf : ContMDiffOn SB I₀ ∞ f U) (k l : Fin 2) :
    EqOn (surfaceDevelopingDualDerivative κ k (surfaceDevelopingDualDerivative κ l f))
      (surfaceDevelopingDualDerivative κ l (surfaceDevelopingDualDerivative κ k f)) U := by
  intro x hx
  obtain ⟨g, hg⟩ := exists_surfaceCompactSmoothTest_eventuallyEq hU hf hx
  have he (a b : Fin 2) := (surfaceDevelopingDualDerivative_eventuallyEq
    (surfaceDevelopingDualDerivative_eventuallyEq hg κ b) κ a).eq_of_nhds
  rw [← he k l, ← he l k]
  let D := surfaceDevelopingDualTestEnd c hc hcovers κ hκ hImm hUint
  have h := surfaceDevelopingDualTestEnd_commute c hc hcovers κ hκ hImm hUint k l
  exact congrArg (fun A : Module.End ℝ (SurfaceCompactSmoothTests U) => (A g).val x) h.eq

end PLaplaceGenus

#print axioms PLaplaceGenus.contMDiffOn_surfaceDevelopingDualDerivative
#print axioms PLaplaceGenus.surfaceDevelopingDualDerivative_commute_on
