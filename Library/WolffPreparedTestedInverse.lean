import WolffPreparedCorrectionWindows
import SurfaceDevelopingAmbientCorrectionInverse
import WolffAmbientToSubdomainTestedInverse
import WolffAmbientIntegralToSubdomainInverse

noncomputable section

set_option maxHeartbeats 3400000

open Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [Fintype ι] [ChartedSpace H M] [IsManifold HS ∞ M]

set_option linter.defProp false in
/-- The tested inverse used by the fixed point has its forcing on the
original solving region and its solution on the actual full-disc region. -/
def PreparedCorrectionWindows.tested_graph_inverse
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ _root_.atlas H M)
    (hCover : (⋃ i, (c i).innerSource) = univ)
    (Φ : M → E) (hΦ : ContMDiff HS IE ∞ Φ) (hImm : ∀ x, Injective (mfderiv HS IE Φ x))
    (ρ : SmoothPartitionOfUnity ι HS M univ)
    {D G : Opens M} (hDG : D ≤ G)
    (hD : (D : Set M) ⊆ (HS).interior M) (hG : (G : Set M) ⊆ (HS).interior M)
    {Ω W : ι → Opens E} {g : ι → OpenPartialHomeomorph M E}
    {δ h : ℝ} {N : ℕ}
    {A : DevelopingScalarAtlas (developingSubdomainMeasure (surfaceDevelopingAreaMeasure c Φ ρ) D) Ω}
    (Q : PreparedCorrectionWindows (surfaceDevelopingAreaMeasure c Φ ρ) D G Ω W g A δ h N)
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    (ha : ∀ k j, ContMDiff HS IR ∞ (a k j)) (hb : ∀ j, ContMDiff HS IR ∞ (b j))
    (hd : ContMDiff HS IR ∞ d)
    {Cext Cinv : ℝ} (hh : 0 < h) (hCinv : 0 ≤ Cinv) :=
  let μ := surfaceDevelopingAreaMeasure c Φ ρ
  let νD := μ.restrict D
  let νG := μ.restrict G
  letI := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc hΦ ρ
  let PD : Module.End ℝ (SurfaceCompactSmoothTests (D : Set M)) := surfaceDevelopingTransposeEnd c hc hCover Φ hΦ hImm hD a b d ha hb hd
  let PG : Module.End ℝ (SurfaceCompactSmoothTests (G : Set M)) := surfaceDevelopingTransposeEnd c hc hCover Φ hΦ hImm hG a b d ha hb hd
  fun (J : ∀ i, Lp ℝ 2 νD →L[ℝ] ChartValue (Ω i))
      (Ext : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph W 2 Q.wideRead)
      (R₀ : Lp ℝ 2 νG →L[ℝ] Lp ℝ 2 νG)
      (R₄ : ChartSobolevGraph W 2 Q.wideRead →L[ℝ] ChartSobolevGraph Q.V 4 Q.read)
      (hExt : ∀ f, lpMeasureRestrictionL (Measure.restrict_mono_set μ hDG) (Ext f).val.1 = f.val.1 ∧
        Real.sqrt (chartSobolevGraphNormSq h (Ext f)) ≤ Cext * Real.sqrt (chartSobolevGraphNormSq h f))
      (hR₄ : ∀ f, (R₄ f).val.1 = R₀ f.val.1 ∧ Real.sqrt (chartSobolevGraphNormSq h (R₄ f)) ≤
        (Cinv / h) * Real.sqrt (chartSobolevGraphNormSq h f))
      (hDist : ∀ (F : Lp ℝ 2 νG) (f : SurfaceCompactSmoothTests G),
        (∫ x, (R₀ F : M → ℝ) x * ((h^2) • PG f).val x ∂νG) = ∫ x, F x * f.val x ∂νG) =>
    let hAmbient := surfaceDeveloping_ambient_H4RightInverse_of_extension c hc hCover Φ hΦ hImm ρ
      G.isOpen.measurableSet hDG hD hG Ω W Q.V J Q.wideRead Q.read a b d ha hb hd hh hCinv
      Ext (fun f => (hExt f).1) (fun f => (hExt f).2) R₀ R₄ hR₄ hDist
    let S : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph Q.V 4 Q.read := hAmbient.choose
    let hS := hAmbient.choose_spec
    ambientIntegralToSubdomainTestedInverse μ D Q.U G Q.subset Q.outer hDG Q.atlas
      (fun i => (g i).symm) (fun i _ hq => (Q.inverse i _ hq).symm)
      J Q.read (fun u i => Q.read_exact i u) S hh PD
      (fun f => (hS f).2.1) (fun f t => (hS f).2.2 t)



end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedCorrectionWindows.tested_graph_inverse
