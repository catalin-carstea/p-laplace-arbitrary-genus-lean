import WolffPreparedH4Lift
import WolffPreparedTestedInverse

noncomputable section

set_option maxHeartbeats 680000
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true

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
/-- The exact graph right inverse on the actual correction domain,
obtained from the tested ambient inverse and its H⁴ lift. -/
def PreparedCorrectionWindows.exists_preparedLinearAtWavelength
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ _root_.atlas H M)
    (hCover : (⋃ i, (c i).innerSource) = univ)
    (Φ : M → E) (hΦ : ContMDiff HS IE ∞ Φ) (hImm : ∀ x, Injective (mfderiv HS IE Φ x))
    (ρ : SmoothPartitionOfUnity ι HS M univ)
    {D G : Opens M} (hDG : D ≤ G) (hD : (D : Set M) ⊆ (HS).interior M)
    {Ω W : ι → Opens E} {g : ι → OpenPartialHomeomorph M E}
    {A : DevelopingScalarAtlas (developingSubdomainMeasure (surfaceDevelopingAreaMeasure c Φ ρ) D) Ω}
    {δ h : ℝ} {N : ℕ}
    (Q : PreparedCorrectionWindows (surfaceDevelopingAreaMeasure c Φ ρ) D G Ω W g A δ h N)
    (hg : ∀ i, EqOn (g i) Φ (g i).source)
    (hInt : ∀ i, (g i).source ⊆ (HS).interior M)
    (hArea : ∀ i, Measure.map (g i).symm ((volume : Measure E).restrict (g i).target) =
      (surfaceDevelopingAreaMeasure c Φ ρ).restrict (g i).source)
    (hG : (G : Set M) ⊆ (HS).interior M)
    (p : ℝ) (a : Fin 2 → Fin 2 → M → ℝ) (ℓ : Fin 2 → M → ℝ)
    (ha : ∀ k j, ContMDiff HS IR ∞ (a k j))
    (B : ι → E → Mat₂) (L : ι → Fin 2 → E → ℝ)
    (hB : ∀ i k j, EqOn (fun q => B i q k j) (a k j ∘ (g i).symm) (W i))
    (hL : ∀ i j, EqOn (L i j) (ℓ j ∘ (g i).symm) (W i))
    (hb : ∀ j, ContMDiff HS IR ∞ (surfaceDevelopingPhysicalDrift Φ p h a ℓ j))
    (hd : ContMDiff HS IR ∞ (fun x => correctionPhysicalMass p h (fun k j => a k j x)
      (fun l k j => surfaceDevelopingDualDerivative Φ l (a k j) x) (fun j => ℓ j x)))
    (R : Lp ℝ 2 ((surfaceDevelopingAreaMeasure c Φ ρ).restrict G) →L[ℝ] Lp ℝ 2 ((surfaceDevelopingAreaMeasure c Φ ρ).restrict G))
    {C₄ C₀ Cext : ℝ} (hC₄ : 0 ≤ C₄) (hC₀ : 0 ≤ C₀)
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
      ∀ (F : Lp ℝ 2 ((surfaceDevelopingAreaMeasure c Φ ρ).restrict G)) (f : SurfaceCompactSmoothTests G),
        (∫ x, (R F : M → ℝ) x * ((h^2) • P f).val x ∂((surfaceDevelopingAreaMeasure c Φ ρ).restrict G)) =
          ∫ x, F x * f.val x ∂((surfaceDevelopingAreaMeasure c Φ ρ).restrict G))
    (J : ∀ i, Lp ℝ 2 ((surfaceDevelopingAreaMeasure c Φ ρ).restrict D) →L[ℝ] ChartValue (Ω i))
    (Ext : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph W 2 Q.wideRead)
    (hExt : ∀ f, lpMeasureRestrictionL (Measure.restrict_mono_set (surfaceDevelopingAreaMeasure c Φ ρ) hDG)
        (Ext f).val.1 = f.val.1 ∧
      Real.sqrt (chartSobolevGraphNormSq h (Ext f)) ≤ Cext * Real.sqrt (chartSobolevGraphNormSq h f)) :=
  let μ := surfaceDevelopingAreaMeasure c Φ ρ
  let : IsFiniteMeasure μ := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc hΦ ρ
  let b := surfaceDevelopingPhysicalDrift Φ p h a ℓ
  let d (x : M) := correctionPhysicalMass p h (fun k j => a k j x)
    (fun l k j => surfaceDevelopingDualDerivative Φ l (a k j) x) (fun j => ℓ j x)
  let hLift := PreparedCorrectionWindows.exists_direct_H4_lift (μ := μ) (A := A)
    Q c hc hCover Φ hΦ hImm hg hInt hArea hG p a ℓ ha B L hB hL hb hd R hC₄ hC₀ hh hOne hDisc hR hRes hDist
  let hCinv : 0 ≤ wolffDirectGraphH4Constant M ι hC₄ C₀ := Real.sqrt_nonneg _
  let tested := PreparedCorrectionWindows.tested_graph_inverse
    (Cext := Cext) (Cinv := wolffDirectGraphH4Constant M ι hC₄ C₀)
    c hc hCover Φ hΦ hImm ρ hDG hD hG Q a b d ha hb hd hh hCinv J
  tested (by
    have extension := Ext
    dsimp (config := { failIfUnchanged := false, instances := true }) only at extension ⊢
    with_reducible exact extension) R (by
    have lift := hLift.choose
    dsimp (config := { failIfUnchanged := false, instances := true }) only at lift ⊢
    with_reducible exact lift) hExt (by
    have hValue := hLift.choose_spec
    dsimp (config := { failIfUnchanged := false, instances := true }) only [wolffDirectGraphH4Constant, id] at hValue ⊢
    with_reducible exact hValue) hDist

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedCorrectionWindows.exists_preparedLinearAtWavelength
