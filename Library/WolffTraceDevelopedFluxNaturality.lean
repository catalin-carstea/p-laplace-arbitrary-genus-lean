import WolffIntrinsicMetricFluxOfDeveloped
import WolffTraceInteriorWeakRestriction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter TopologicalSpace Matrix
open scoped Manifold ContDiff Topology Matrix

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "Dκ" => mfderiv I 𝓘(ℝ, E)

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N]

/-- The tangent flux built from the common developing coordinate data
pushes through the interior inclusion of the smaller trace surface. -/
theorem developedIntrinsicMetricFlux_natural_openSurface
    (e : OpenPartialHomeomorph M N) (he : ContMDiffOn I I 1 e e.source)
    (κM : M → E) (κN : N → E)
    (hκN : ContMDiff I 𝓘(ℝ, E) 1 κN)
    (hImmM : ∀ x, Injective (Dκ κM x)) (hImmN : ∀ y, Injective (Dκ κN y))
    (hκ : EqOn κM (κN ∘ e) e.source)
    (p : ℝ) (BM : M → Mat₂) (BN : N → Mat₂)
    (σM : M → ℝ) (σN : N → ℝ) (wM : M → Covector) (wN : N → Covector)
    (hB : EqOn BM (BN ∘ e) e.source) (hσ : EqOn σM (σN ∘ e) e.source)
    (hw : EqOn wM (wN ∘ e) e.source) {x : M} (hx : x ∈ e.source) :
    mfderiv I I e x (developedIntrinsicMetricFlux κM p BM σM wM x) =
      developedIntrinsicMetricFlux κN p BN σN wN (e x) := by
  have hEq : κM =ᶠ[nhds x] κN ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact hκ hy
  have hD : Dκ κM x = (Dκ κN (e x)).comp (mfderiv I I e x) :=
    hEq.mfderiv_eq.trans (mfderiv_comp x ((hκN (e x)).mdifferentiableAt (by decide))
      (((he x hx).contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by decide)))
  apply hImmN (e x)
  calc
    _ = (show E from Dκ κM x (developedIntrinsicMetricFlux κM p BM σM wM x)) :=
      (congrArg (fun L : TangentSpace I x →L[ℝ] E => L
        (developedIntrinsicMetricFlux κM p BM σM wM x)) hD).symm
    _ = WithLp.toLp 2 (σM x • fluxVector p (BM x) (wM x)) :=
      developedIntrinsicMetricFlux_mfderiv κM hImmM p BM σM wM x
    _ = WithLp.toLp 2 (σN (e x) • fluxVector p (BN (e x)) (wN (e x))) := by
      rw [hσ hx, hB hx, hw hx]
      rfl
    _ = _ := (developedIntrinsicMetricFlux_mfderiv κN hImmN p BN σN wN (e x)).symm

/-- Restriction of an ambient C¹ representative to the compact trace
surface preserves its C¹ read. -/
theorem contMDiff_one_traceRepresentative
    (j : M → N) (hj : ContMDiff I I 1 j) {D : Set N} (hD : ∀ x, j x ∈ D)
    {u : N → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D) :
    ContMDiff I 𝓘(ℝ, ℝ) 1 (u ∘ j) := by
  intro x
  apply (hu.comp hj.contMDiffOn (fun x _ => hD x) x (mem_univ x)).contMDiffAt
  exact univ_mem

#print axioms developedIntrinsicMetricFlux_natural_openSurface
#print axioms contMDiff_one_traceRepresentative
end PLaplaceGenus.Wolff
