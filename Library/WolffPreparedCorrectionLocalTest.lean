import WolffPreparedCorrectionWindows
import WolffIntrinsicPhysicalChartRead
import WolffRestrictedChartGraphTest

noncomputable section

open Function MeasureTheory Metric Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [Fintype ι] [ChartedSpace H M] [IsManifold HS ∞ M]

omit [Fintype ι] in
/-- The local full-disc equation for the selected wide reads follows
from the physical inverse tested on the same intrinsic transpose. -/
theorem PreparedCorrectionWindows.local_inverse_test
    {μ : Measure M} [IsFiniteMeasure μ]
    {D G : Opens M} {Ω W : ι → Opens E} {g : ι → OpenPartialHomeomorph M E}
    {A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω} {δ h : ℝ} {N : ℕ}
    (Q : PreparedCorrectionWindows μ D G Ω W g A δ h N)
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ _root_.atlas H M)
    (hCover : (⋃ i, (c i).innerSource) = univ)
    (Φ : M → E) (hΦ : ContMDiff HS IE ∞ Φ) (hImm : ∀ x, Injective (mfderiv HS IE Φ x))
    (hg : ∀ i, EqOn (g i) Φ (g i).source)
    (hInt : ∀ i, (g i).source ⊆ (HS).interior M)
    (hArea : ∀ i, Measure.map (g i).symm ((volume : Measure E).restrict (g i).target) =
      μ.restrict (g i).source)
    (hG : (G : Set M) ⊆ (HS).interior M)
    (p : ℝ) (a : Fin 2 → Fin 2 → M → ℝ) (ℓ : Fin 2 → M → ℝ)
    (ha : ∀ k j, ContMDiff HS IR ∞ (a k j))
    (B : ι → E → Mat₂) (L : ι → Fin 2 → E → ℝ)
    (hB : ∀ i k j, EqOn (fun q => B i q k j) (a k j ∘ (g i).symm) (W i))
    (hL : ∀ i j, EqOn (L i j) (ℓ j ∘ (g i).symm) (W i))
    (hb : ∀ j, ContMDiff HS IR ∞ (surfaceDevelopingPhysicalDrift Φ p h a ℓ j))
    (hd : ContMDiff HS IR ∞ (fun x => correctionPhysicalMass p h (fun k j => a k j x)
      (fun l k j => surfaceDevelopingDualDerivative Φ l (a k j) x) (fun j => ℓ j x)))
    (R : Lp ℝ 2 (μ.restrict G) →L[ℝ] Lp ℝ 2 (μ.restrict G))
    (hDist : let b := surfaceDevelopingPhysicalDrift Φ p h a ℓ
      let d (x : M) := correctionPhysicalMass p h (fun k j => a k j x)
        (fun l k j => surfaceDevelopingDualDerivative Φ l (a k j) x) (fun j => ℓ j x)
      let P := surfaceDevelopingTransposeEnd c hc hCover Φ hΦ hImm hG a b d ha hb hd
      ∀ (F : Lp ℝ 2 (μ.restrict G)) (f : SurfaceCompactSmoothTests G),
        (∫ x, (R F : M → ℝ) x * ((h^2) • P f).val x ∂(μ.restrict G)) =
          ∫ x, F x * f.val x ∂(μ.restrict G)) :
    ∀ (F : ChartSobolevGraph W 2 Q.wideRead) i q, ballOpens q (2*h) ≤ W i →
      ∀ f : E → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ ballOpens q (2*h) →
      (∫ x in ballOpens q (2*h), Q.wideRead i (R F.val.1) x *
        (h^2 * divergenceTestExpression (physicalChartTransposePrincipalL (B i))
          (physicalChartDivergenceDrift p h (B i) (L i)) (physicalChartMass p h (B i) (L i)) f x)) =
        ∫ x in ballOpens q (2*h), Wkp.value 2 (F.val.2 i) x * f x := by
  have hCov : (univ : Set M) ⊆ ⋃ i, (c i).source := by
    rw [← hCover]
    exact iUnion_mono fun i => (c i).innerSource_subset_source
  intro F i q hq f hf hs
  have hCoeff := physicalChartCoefficients_read_intrinsic c hc hCov Φ hΦ hImm
    (g i) (hg i) (hInt i) (W i).isOpen (Q.wide_target i) p h a ℓ ha (B i) (L i) (hB i) (hL i)
  exact restrictedChartGraph_inverse_test μ c hc hCover Φ hΦ hImm (g i) (hg i)
    (hInt i) (hArea i) i (Q.wide_target i) hG (Q.wide_physical i)
    a _ _ ha hb hd _ _ _ hCoeff.1 hCoeff.2.1 hCoeff.2.2 R hDist
    Q.wideRead (Q.wide_exact i) F q hq f hf hs

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedCorrectionWindows.local_inverse_test
