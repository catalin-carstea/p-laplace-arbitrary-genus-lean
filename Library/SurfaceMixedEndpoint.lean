import SurfaceExponentInfimum
import SurfaceBulkProperties
import MixedEnergyLimits

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology BigOperators
namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hq : 1 < q) (hpTop : p ≠ ⊤) (hqTop : q ≠ ⊤) (hpq : p ≤ q)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source x).det)
    [∀ i, IsFiniteMeasure (volume.restrict (((toSobolevChartFamily c hc horient).domain i) : Set ChartPlane))]
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
local notation "a" => toSobolevChartFamily c hc horient
local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "Vq" => SobolevChartFamily.compatibleSubmodule (p := q) a hqTop
local notation "Tp" => surfaceBoundaryTraceL c hc horient hp hpTop
local notation "Tq" => surfaceBoundaryTraceL c hc horient hq hqTop

include hinner root hroot in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Small-scale limit for the actual two-exponent surface energy over the q trace fiber. -/
theorem surface_mixed_energy_low_endpoint
    (g : SurfaceMetricInCharts c) (σp σq : M → ℝ)
    (hσp : Continuous σp) (hσq : Continuous σq)
    (hposp : ∀ x, 0 < σp x) (hposq : ∀ x, 0 < σq x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (wp : Vp) (wq : Vq)
    (hw : (a).compatibleExponent hpTop hqTop hpq wq = wp)
    {I : Type*} {l : Filter I} (s : I → ℝ) (hs : ∀ᶠ t in l, 0 < s t)
    (ht : Tendsto (fun t => (s t) ^ (q.toReal - p.toReal)) l (𝓝 0)) :
    Tendsto (fun t => ((s t) ^ p.toReal)⁻¹ *
      sInf ((fun v : Vq => surfaceBulk hpTop c hc horient g σp ρ hρ ((a).compatibleExponent hpTop hqTop hpq v) +
        surfaceBulk hqTop c hc horient g σq ρ hρ v) '' {v | Tq v = s t • Tq wq})) l
      (𝓝 (surfaceReducedEnergy hp hpTop c hc horient g σp ρ hρ (Tp wp))) := by
  let J := (a).compatibleExponent hpTop hqTop hpq
  let A : Vp → ℝ := surfaceBulk hpTop c hc horient g σp ρ hρ
  let B : Vq → ℝ := surfaceBulk hqTop c hc horient g σq ρ hρ
  obtain ⟨hAc, hAn, hAh⟩ := surfaceBulk_properties hp hpTop c hc horient g σp hσp hposp ρ hρ
  obtain ⟨_, hBn, hBh⟩ := surfaceBulk_properties hq hqTop c hc horient g σq hσq hposq ρ hρ
  obtain ⟨U, _, hU, hmin⟩ := exists_continuous_surfaceEnergy_minimizer hp hpTop c hc horient hinner root hroot g σp hσp hposp ρ hρ
  let u := U (Tp wp)
  have hu : Tp u = Tp wp := hU _
  have hmin' : ∀ v : Vp, Tp v = Tp wp → A u ≤ A v := hmin _
  have hE : surfaceReducedEnergy hp hpTop c hc horient g σp ρ hρ (Tp wp) = A u := by
    change sInf (A '' {v | Tp v = Tp wp}) = A u
    exact IsLeast.csInf_eq ⟨⟨u, hu, rfl⟩, by rintro x ⟨v, hv, rfl⟩; exact hmin' v hv⟩
  rw [hE]
  apply tendsto_mixed_energy_scaled (Tq).toLinearMap (fun v => A (J v)) B p.toReal q.toReal
    (fun r hr v => by simp only [map_smul]; exact hAh r hr (J v)) hBh (Tq wq) (A u)
    ⟨wq, rfl⟩
    (fun v hv => hmin' (J v) (exponentFiber_subset c hc horient hinner hp hq hpTop hqTop hpq wp wq hw v hv))
    (fun δ hδ => exponentFiber_energy_near c hc horient hinner hp hq hpTop hqTop hpq wp wq hw u hu A hAc hδ)
    (fun v _ => hBn v) s hs ht

include hp hinner root hroot in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem surface_mixed_energy_high_endpoint
    (g : SurfaceMetricInCharts c) (σp σq : M → ℝ)
    (hσp : Continuous σp) (hσq : Continuous σq)
    (hposp : ∀ x, 0 < σp x) (hposq : ∀ x, 0 < σq x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (wq : Vq)
    {I : Type*} {l : Filter I} (s : I → ℝ) (hs : ∀ᶠ t in l, 0 < s t)
    (ht : Tendsto (fun t => (s t) ^ (p.toReal - q.toReal)) l (𝓝 0)) :
    Tendsto (fun t => ((s t) ^ q.toReal)⁻¹ *
      sInf ((fun v : Vq => surfaceBulk hpTop c hc horient g σp ρ hρ ((a).compatibleExponent hpTop hqTop hpq v) +
        surfaceBulk hqTop c hc horient g σq ρ hρ v) '' {v | Tq v = s t • Tq wq})) l
      (𝓝 (surfaceReducedEnergy hq hqTop c hc horient g σq ρ hρ (Tq wq))) := by
  let J := (a).compatibleExponent hpTop hqTop hpq
  let A : Vp → ℝ := surfaceBulk hpTop c hc horient g σp ρ hρ
  let B : Vq → ℝ := surfaceBulk hqTop c hc horient g σq ρ hρ
  obtain ⟨_, hAn, hAh⟩ := surfaceBulk_properties hp hpTop c hc horient g σp hσp hposp ρ hρ
  obtain ⟨_, _, hBh⟩ := surfaceBulk_properties hq hqTop c hc horient g σq hσq hposq ρ hρ
  obtain ⟨U, _, hU, hmin⟩ := exists_continuous_surfaceEnergy_minimizer hq hqTop c hc horient hinner root hroot g σq hσq hposq ρ hρ
  let u := U (Tq wq)
  have hu : Tq u = Tq wq := hU _
  have hmin' : ∀ v : Vq, Tq v = Tq wq → B u ≤ B v := hmin _
  have hE : surfaceReducedEnergy hq hqTop c hc horient g σq ρ hρ (Tq wq) = B u := by
    change sInf (B '' {v | Tq v = Tq wq}) = B u
    exact IsLeast.csInf_eq ⟨⟨u, hu, rfl⟩, by rintro x ⟨v, hv, rfl⟩; exact hmin' v hv⟩
  rw [hE]
  have hlim := tendsto_mixed_energy_scaled (Tq).toLinearMap B (fun v => A (J v)) q.toReal p.toReal
    hBh (fun r hr v => by simp only [map_smul]; exact hAh r hr (J v)) (Tq wq) (B u)
    ⟨wq, rfl⟩ hmin' (fun δ hδ => ⟨u, hu, lt_add_of_pos_right _ hδ⟩)
    (fun v _ => hAn (J v)) s hs ht
  change Tendsto (fun t => ((s t) ^ q.toReal)⁻¹ *
    sInf ((fun v : Vq => A (J v) + B v) '' {v | Tq v = s t • Tq wq})) l (𝓝 (B u))
  have heq : (fun v : Vq => A (J v) + B v) = (fun v => B v + A (J v)) :=
    funext fun v => add_comm _ _
  rw [heq]
  exact hlim

#print axioms surface_mixed_energy_low_endpoint
#print axioms surface_mixed_energy_high_endpoint
end PLaplaceGenus
