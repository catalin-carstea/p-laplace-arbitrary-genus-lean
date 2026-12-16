import WolffIntrinsicMetricFluxOfDeveloped
import TauCeti.Analysis.Calculus.Gradient

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Function Set TopologicalSpace Matrix
open scoped ContDiff Manifold Gradient Matrix

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "Dκ" => mfderiv I 𝓘(ℝ, E)
local notation "Dₘ" => mfderiv I 𝓘(ℝ, ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The differential in the dual developing frame. -/
def developedIntrinsicCovector (κ : M → E) (u : M → ℝ) (x : M) : Covector :=
  fun k => surfaceDevelopingDualDerivative κ k u x

/-- The canonical developed covector of the common scalar function reads
the gradient of its local developed representative. -/
theorem developedIntrinsicCovector_eq_of_eventuallyEq
    (κ : M → E) (hImm : ∀ x, Injective (Dκ κ x))
    (u : M → ℝ) (f : E → ℝ) {x : M}
    (hκ : MDifferentiableAt I 𝓘(ℝ, E) κ x) (hf : DifferentiableAt ℝ f (κ x))
    (hRead : u =ᶠ[nhds x] f ∘ κ) :
    developedIntrinsicCovector κ u x = WithLp.ofLp (gradient f (κ x)) := by
  have hChain : Dₘ u x = (fderiv ℝ f (κ x)).comp (Dκ κ x) := by
    rw [hRead.mfderiv_eq, mfderiv_comp x hf.mdifferentiableAt hκ, mfderiv_eq_fderiv]
    rfl
  funext k
  change Dₘ u x (surfaceDevelopingDualVector κ k x) = _
  rw [hChain]
  change fderiv ℝ f (κ x) (Dκ κ x (surfaceDevelopingDualVector κ k x)) =
    (WithLp.ofLp (gradient f (κ x))) k
  rw [mfderiv_surfaceDevelopingDualVector κ hImm]
  rw [← EuclideanSpace.inner_basisFun_real, ← toDual_gradient]
  rfl

/-- The reference-chart covector and the actual developed differential
are the same differential in the two coordinate frames. -/
theorem developedIntrinsicCovector_eq_ref_inverseTranspose
    [T2Space M] [IsManifold I ∞ M]
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (Dκ κ x))
    (u : M → ℝ) (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {q : E} (hq : q ∈ c.coordinateClosure) :
    developedIntrinsicCovector κ u (c.coordinates.symm q) =
      (surfaceDevelopingJacobian κ c q)⁻¹ᵀ *ᵥ surfaceChartCovector u c q := by
  funext k
  rw [developedIntrinsicCovector, surfaceDevelopingDualDerivative_eq_chart κ hκ hImm u c hc k hq]
  unfold surfaceDevelopingDualChartDerivative
  rw [dotProduct_mulVec, dotProduct_single, mul_one, ← Matrix.mulVec_transpose]

/-- A scalar pulled back by the open interior inclusion has the same
developed covector in the common developing coordinate. -/
theorem developedIntrinsicCovector_natural_openSurface
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
    (e : OpenPartialHomeomorph M N) (he : ContMDiffOn I I 1 e e.source)
    (κM : M → E) (κN : N → E) (hκN : ContMDiff I 𝓘(ℝ, E) 1 κN)
    (hImmM : ∀ x, Injective (Dκ κM x)) (hImmN : ∀ x, Injective (Dκ κN x))
    (hκ : EqOn κM (κN ∘ e) e.source)
    (uM : M → ℝ) (uN : N → ℝ) (hu : EqOn uM (uN ∘ e) e.source)
    {x : M} (hx : x ∈ e.source) (hU : MDifferentiableAt I 𝓘(ℝ, ℝ) uN (e x)) :
    developedIntrinsicCovector κM uM x = developedIntrinsicCovector κN uN (e x) := by
  have hEq : κM =ᶠ[nhds x] κN ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact hκ hy
  have hEqU : uM =ᶠ[nhds x] uN ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact hu hy
  have heD := (((he x hx).contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by decide))
  have hD : Dκ κM x = (Dκ κN (e x)).comp (mfderiv I I e x) :=
    hEq.mfderiv_eq.trans (mfderiv_comp x ((hκN (e x)).mdifferentiableAt (by decide)) heD)
  have hDU : Dₘ uM x = (Dₘ uN (e x)).comp (mfderiv I I e x) :=
    hEqU.mfderiv_eq.trans (mfderiv_comp x hU heD)
  funext k
  let t := surfaceDevelopingDualVector κM k x
  let s := surfaceDevelopingDualVector κN k (e x)
  have hVec : mfderiv I I e x t = s := by
    apply hImmN (e x)
    calc
      _ = (show E from Dκ κM x t) :=
        (congrArg (fun L : TangentSpace I x →L[ℝ] E => L t) hD).symm
      _ = EuclideanSpace.basisFun (Fin 2) ℝ k := mfderiv_surfaceDevelopingDualVector κM hImmM k x
      _ = _ := (mfderiv_surfaceDevelopingDualVector κN hImmN k (e x)).symm
  change Dₘ uM x t = Dₘ uN (e x) s
  exact (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L t) hDU).trans
    (congrArg (fun v : TangentSpace I (e x) => Dₘ uN (e x) v) hVec)

#print axioms developedIntrinsicCovector_eq_of_eventuallyEq
#print axioms developedIntrinsicCovector_eq_ref_inverseTranspose
#print axioms developedIntrinsicCovector_natural_openSurface
end PLaplaceGenus.Wolff
