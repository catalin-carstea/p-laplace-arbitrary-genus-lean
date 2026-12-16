import WolffPreparedCorrectionLocalTest
import WolffPhysicalLpChartGraphInverse
import WolffMovingWindowGeometry

noncomputable section

set_option maxHeartbeats 600000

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

set_option linter.defProp false in
/-- The ambient right inverse acquires an H⁴ graph read on the actual
full-disc region, with one constant independent of its windows. -/
def PreparedCorrectionWindows.exists_direct_H4_lift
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
    {C₄ C₀ : ℝ} (hC₄ : 0 ≤ C₄) (hC₀ : 0 ≤ C₀)
    (hh : 0 < h) (hOne : h ≤ 1) (hDisc : 3*h ≤ δ/2) (hR : ‖R‖ ≤ C₀ / h)
    (hRes : ∀ i q, MapsTo (affineDilation q h) (ball 0 3) (g i).target →
      let T := affineDilation q h
      LocalRescaledDriftBounds 3 (1/2) (3/2) C₄ C₄ C₄ C₄ C₄
        (physicalChartTransposePrincipalL (B i) ∘ T)
        (fun y => h • physicalChartDivergenceDrift p h (B i) (L i) (T y))
        (fun y => h^2 * physicalChartMass p h (B i) (L i) (T y)))
    (hDist : let b := surfaceDevelopingPhysicalDrift Φ p h a ℓ
      let d (x : M) := correctionPhysicalMass p h (fun k j => a k j x)
        (fun l k j => surfaceDevelopingDualDerivative Φ l (a k j) x) (fun j => ℓ j x)
      let P := surfaceDevelopingTransposeEnd c hc hCover Φ hΦ hImm hG a b d ha hb hd
      ∀ (F : Lp ℝ 2 (μ.restrict G)) (f : SurfaceCompactSmoothTests G),
        (∫ x, (R F : M → ℝ) x * ((h^2) • P f).val x ∂(μ.restrict G)) =
          ∫ x, F x * f.val x ∂(μ.restrict G)) :=
  have hhδ : 2*h ≤ δ/2 := by linarith
  have hLocal (i : ι) (q : E) (hq : q ∈ Q.K i) :
      MapsTo (affineDilation q h) (ball 0 3) (g i).target :=
    (mapsTo_affineDilation_ball_of_margin hh
      (show h*3 ≤ δ/2 by linarith) (Q.margin i q hq)).mono_right (Q.wide_target i)
  have hTest := PreparedCorrectionWindows.local_inverse_test
    (μ := μ) (D := D) (G := G) (Ω := Ω) (W := W) (g := g)
    (A := A) (δ := δ) (h := h) (N := N)
    Q c hc hCover Φ hΦ hImm hg hInt hArea hG p a ℓ ha B L hB hL hb hd R hDist
  exists_physicalLpChartGraph_H4_rightInverse
    (δ := δ / 2) (h := h) (C := C₄) (C₀ := C₀) (μ.restrict G) Q.V W Q.K hC₄ hC₀
    Q.compact Q.core Q.margin hh hOne hhδ Q.read Q.wideRead R
    (fun i => physicalChartTransposePrincipalL (B i))
    (fun i => physicalChartDivergenceDrift p h (B i) (L i))
    (fun i => physicalChartMass p h (B i) (L i))
    hR Q.wide_contract Q.read_agree (fun i q hq _ => hRes i q (hLocal i q hq))
    (fun F i q _ hball => hTest F i q hball)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedCorrectionWindows.exists_direct_H4_lift
