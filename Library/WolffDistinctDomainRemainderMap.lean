import WolffDevelopingAtlasRemainderMap
import WolffRemainderRestriction

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency true

open Function MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M Y ι T : Type*} [MeasurableSpace M] [MeasurableSpace Y] [Fintype ι]
  {μ : Measure M} {ν : Measure Y} {Ω U : ι → Opens E}
  {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}
  {L : ∀ i, Lp ℝ 2 ν →L[ℝ] ChartValue (U i)}

/-- Compose the ambient remainder map with exact order-two graph restriction.
The quadratic bound remains in the ambient correction norm. -/
theorem exists_distinctDomain_remainderMap
    (A : DevelopingScalarAtlas μ Ω) (B : DevelopingScalarAtlas ν U)
    (hL : ∀ (f : Lp ℝ 2 ν) i, (L i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (U i)]
      (f : Y → ℝ) ∘ B.read i)
    (hΩ : ∀ i, Ω i ≤ U i) (incl : M → Y)
    (hread : ∀ i, EqOn (B.read i) (incl ∘ A.read i) (Ω i))
    (restrict₂ : ChartSobolevGraph U 2 L →L[ℝ] ChartSobolevGraph Ω 2 J)
    (restrict₄ : ChartSobolevGraph U 4 L →L[ℝ] ChartSobolevGraph Ω 4 J)
    (hchart₂ : ∀ u i, (restrict₂ u).val.2 i = Wkp.restrictL (hΩ i) 2 (u.val.2 i))
    (hchart₄ : ∀ u i, (restrict₄ u).val.2 i = Wkp.restrictL (hΩ i) 4 (u.val.2 i))
    (p h δ C_N : ℝ) (hδ : 0 ≤ δ)
    (a : Y → E) (c P G : (Fin 2 × Fin 2) → Y → ℝ) (q : Y → ℝ)
    (hrestrict₂ : ∀ u, normalizedSurfaceGraphNorm h (restrict₂ u) ≤ normalizedSurfaceGraphNorm h u)
    (hPair : ∀ r s : ChartSobolevGraph U 4 L,
      normalizedSurfaceGraphNorm h r ≤ δ → normalizedSurfaceGraphNorm h s ≤ δ →
      ∃ v : ChartSobolevGraph U 2 L, DevelopingRemainderRead B p h a c P G q r s v ∧
        normalizedSurfaceGraphNorm h v ≤ C_N *
          (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h s) *
          normalizedSurfaceGraphNorm h (r - s))
    :
    ∃ N₀ : ChartSobolevGraph U 4 L → ChartSobolevGraph Ω 2 J,
      N₀ 0 = 0 ∧
      (∀ r, normalizedSurfaceGraphNorm h r ≤ δ →
        DevelopingRemainderRead A p h (a ∘ incl) (fun k => c k ∘ incl)
          (fun k => P k ∘ incl) (fun k => G k ∘ incl) (q ∘ incl) (restrict₄ r) 0 (N₀ r)) ∧
      ∀ r v, normalizedSurfaceGraphNorm h r ≤ δ → normalizedSurfaceGraphNorm h v ≤ δ →
        normalizedSurfaceGraphNorm h (N₀ r - N₀ v) ≤ C_N *
          (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h v) *
            normalizedSurfaceGraphNorm h (r - v) := by
  have hMap := exists_developingAtlas_remainderMap B hL p h a c P G q hδ hPair
  refine Exists.elim hMap (fun N hNdata => ?_)
  have hN₀' := hNdata.1
  have hreadN := hNdata.2.1
  have hLipschitz := hNdata.2.2
  let N₀ (r : ChartSobolevGraph U 4 L) := restrict₂ (N r)
  have hNzero : N₀ 0 = 0 :=
    (congrArg restrict₂ hN₀').trans (map_zero restrict₂)
  have hN (r s : ChartSobolevGraph U 4 L)
      (hr : normalizedSurfaceGraphNorm h r ≤ δ) (hs : normalizedSurfaceGraphNorm h s ≤ δ) :
      normalizedSurfaceGraphNorm h (N₀ r - N₀ s) ≤ C_N *
        (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h s) *
          normalizedSurfaceGraphNorm h (r - s) := by
    let nSmall : ChartSobolevGraph Ω 2 J → ℝ :=
      normalizedSurfaceGraphNorm h (Ω := Ω) (J := J) (k := 2)
    have he : restrict₂ (N r - N s) = N₀ r - N₀ s := map_sub restrict₂ (N r) (N s)
    have hn : nSmall (N₀ r - N₀ s) ≤ nSmall (restrict₂ (N r - N s)) :=
      (congrArg nSmall he.symm).le
    exact hn.trans ((hrestrict₂ (N r - N s)).trans (hLipschitz r s hr hs))
  have hval {k : ℕ} (u : ChartSobolevGraph U k L) (v : ChartSobolevGraph Ω k J)
      (he : ∀ i, v.val.2 i = Wkp.restrictL (hΩ i) k (u.val.2 i)) (i : ι) :
      (Wkp.value k (v.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
        (Wkp.value k (u.val.2 i) : E → ℝ) := by
    have ha := congrArg (fun z : ChartH (Ω i) k => (Wkp.value k z : E → ℝ)) (he i)
    exact ha.eventuallyEq.trans (Wkp.value_restrictL_ae (hΩ i) k (u.val.2 i))
  refine ⟨N₀, hNzero, ?_, hN⟩
  intro r hr
  have hRes := DevelopingRemainderRead.restrict hΩ incl hread
    (hval r (restrict₄ r) (hchart₄ r)) (hval 0 (restrict₄ 0) (hchart₄ 0))
    (hval (N r) (restrict₂ (N r)) (hchart₂ (N r))) (hreadN r hr)
  have he : restrict₄ (0 : ChartSobolevGraph U 4 L) = 0 := map_zero restrict₄
  exact (congrArg (fun s : ChartSobolevGraph Ω 4 J =>
    DevelopingRemainderRead A p h (a ∘ incl) (fun k => c k ∘ incl)
      (fun k => P k ∘ incl) (fun k => G k ∘ incl) (q ∘ incl) (restrict₄ r) s (N₀ r)) he).mp hRes

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_distinctDomain_remainderMap
