import SurfaceMixedCurrent
import SurfaceMixedEndpoint
import SurfaceSmoothTraceDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff BigOperators Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
open scoped Classical
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hpTop : p ≠ ⊤) (hq : 1 < q) (hqTop : q ≠ ⊤) (hpq : p ≤ q)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)

local notation "a" => toSobolevChartFamily c hc horient
local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "Vq" => SobolevChartFamily.compatibleSubmodule (p := q) a hqTop
local notation "Xp" => BoundaryTraceSpace (p := p) c hc
local notation "Xq" => BoundaryTraceSpace (p := q) c hc
local notation "Tp" => surfaceBoundaryTraceL c hc horient hp hpTop
local notation "Tq" => surfaceBoundaryTraceL c hc horient hq hqTop

omit [CompactSpace M] [PreconnectedSpace M] in
/-- The mixed boundary energy is the smaller- and larger-exponent bulk
energies evaluated at their common minimizer in the larger trace class. -/
noncomputable def surfaceMixedReducedEnergy
    (g : SurfaceMetricInCharts c) (σp σq : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (f : Xq) : ℝ :=
  let _ : ∀ i, IsFiniteMeasure (volume.restrict ((a).domain i : Set ChartPlane)) :=
    fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain
  let J : Vq →L[ℝ] Vp := (a).compatibleExponent hpTop hqTop hpq
  sInf ((fun v : Vq => surfaceBulk hqTop c hc horient g σq ρ hρ v +
    surfaceBulk hpTop c hc horient g σp ρ hρ (J v)) '' {v | Tq v = f})

include hp hinner root hroot in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical reduced mixed energy is recovered by integrating
its boundary derivative along each radial trace line. -/
theorem surfaceMixedReducedEnergy_eq_radial_integral
    (g : SurfaceMetricInCharts c) (σp σq : M → ℝ)
    (hσp : Continuous σp) (hσq : Continuous σq)
    (hposp : ∀ x, 0 < σp x) (hposq : ∀ x, 0 < σq x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (f : Xq) :
    let E := surfaceMixedReducedEnergy hpTop hq hqTop hpq c hc horient g σp σq ρ hρ
    E f = ∫ t in (0 : ℝ)..1, fderiv ℝ E (t • f) f := by
  intro E
  obtain ⟨_, Λ, _, _, hd, hI⟩ := exists_surfaceMixedCurrent hp hpTop hq hqTop hpq c hc horient
    hinner root hroot g σp σq hσp hσq hposp hposq ρ hρ
  have hd' (f : Xq) : fderiv ℝ E f = Λ f := (hd f).fderiv
  rw [show (fun t : ℝ => fderiv ℝ E (t • f) f) = (fun t : ℝ => Λ (t • f) f) from
    funext fun t => DFunLike.congr_fun (hd' (t • f)) f]
  exact hI f

include hinner root hroot in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
private theorem surfaceReducedEnergy_continuous_for_recovery
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    Continuous (surfaceReducedEnergy hp hpTop c hc horient g σ ρ hρ) := by
  obtain ⟨_, _, _, _, hd, _, _⟩ := surfaceReducedEnergy_spec hp hpTop c hc horient
    hinner root hroot g σ hσ hpos ρ hρ
  exact continuous_iff_continuousAt.mpr fun f => (hd f).continuousAt

include hp hinner root hroot in
set_option maxHeartbeats 4300000 in
set_option synthInstance.maxHeartbeats 190000 in
set_option backward.isDefEq.respectTransparency false in
/-- Equality of the mixed energies on smooth traces implies equality of both
pure boundary energies. The endpoint limits first give equality on smooth
data, and continuity and density extend it to each full trace space. -/
theorem surface_pure_energy_eq_of_mixedEnergy_eq_on_smooth
    (hlt : p < q)
    (g₁ g₂ : SurfaceMetricInCharts c) (σp₁ σq₁ σp₂ σq₂ : M → ℝ)
    (hσp₁ : Continuous σp₁) (hσq₁ : Continuous σq₁)
    (hσp₂ : Continuous σp₂) (hσq₂ : Continuous σq₂)
    (hposp₁ : ∀ x, 0 < σp₁ x) (hposq₁ : ∀ x, 0 < σq₁ x)
    (hposp₂ : ∀ x, 0 < σp₂ x) (hposq₂ : ∀ x, 0 < σq₂ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let M₁ := surfaceMixedReducedEnergy hpTop hq hqTop hpq c hc horient g₁ σp₁ σq₁ ρ hρ
    let M₂ := surfaceMixedReducedEnergy hpTop hq hqTop hpq c hc horient g₂ σp₂ σq₂ ρ hρ
    let S := smoothSurfaceTraceSubmodule c hc horient hqTop hq
    let P₁ := surfaceReducedEnergy hp hpTop c hc horient g₁ σp₁ ρ hρ
    let P₂ := surfaceReducedEnergy hp hpTop c hc horient g₂ σp₂ ρ hρ
    let Q₁ := surfaceReducedEnergy hq hqTop c hc horient g₁ σq₁ ρ hρ
    let Q₂ := surfaceReducedEnergy hq hqTop c hc horient g₂ σq₂ ρ hρ
    Set.EqOn M₁ M₂ S → P₁ = P₂ ∧ Q₁ = Q₂ := by
  intro M₁ M₂ S P₁ P₂ Q₁ Q₂ hMix
  let _ : ∀ i, IsFiniteMeasure (volume.restrict ((a).domain i : Set ChartPlane)) :=
    fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain
  let J : Vq →L[ℝ] Vp := (a).compatibleExponent hpTop hqTop hpq
  have heq (f : Xq) (hf : f ∈ S) (s : ℝ) : M₁ (s • f) = M₂ (s • f) :=
    hMix (S.smul_mem s hf)
  have hpos : 0 < q.toReal - p.toReal := sub_pos.mpr (ENNReal.toReal_strict_mono hqTop hlt)
  have hlo : Tendsto (fun s : ℝ => s ^ (q.toReal - p.toReal)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hpos.ne'] using
      (Real.continuous_rpow_const hpos.le).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hhi : Tendsto (fun s : ℝ => s ^ (p.toReal - q.toReal)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop hpos
  have hsl : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hsh : ∀ᶠ s : ℝ in atTop, 0 < s := eventually_gt_atTop 0
  have horder₁ : (fun v : Vq => surfaceBulk hpTop c hc horient g₁ σp₁ ρ hρ (J v) +
        surfaceBulk hqTop c hc horient g₁ σq₁ ρ hρ v) =
      fun v => surfaceBulk hqTop c hc horient g₁ σq₁ ρ hρ v +
        surfaceBulk hpTop c hc horient g₁ σp₁ ρ hρ (J v) := funext fun _ => add_comm _ _
  have horder₂ : (fun v : Vq => surfaceBulk hpTop c hc horient g₂ σp₂ ρ hρ (J v) +
        surfaceBulk hqTop c hc horient g₂ σq₂ ρ hρ v) =
      fun v => surfaceBulk hqTop c hc horient g₂ σq₂ ρ hρ v +
        surfaceBulk hpTop c hc horient g₂ σp₂ ρ hρ (J v) := funext fun _ => add_comm _ _
  constructor
  · refine Continuous.ext_on
      (dense_smoothSurfaceTraceSubmodule c hc horient hpTop hp hinner)
      (surfaceReducedEnergy_continuous_for_recovery hp hpTop c hc horient hinner root hroot
        g₁ σp₁ hσp₁ hposp₁ ρ hρ)
      (surfaceReducedEnergy_continuous_for_recovery hp hpTop c hc horient hinner root hroot
        g₂ σp₂ hσp₂ hposp₂ ρ hρ) ?_
    intro f hf
    obtain ⟨wp, ⟨ψ, hψ, hwp⟩, htrace⟩ :=
      (mem_smoothSurfaceTraceSubmodule c hc horient hpTop hp f).mp hf
    obtain ⟨wq, hwq, _⟩ := existsUnique_smoothAtlasSection c hc horient hqTop hψ
    have hw : J wq = wp :=
      compatibleExponent_eq_of_common_values c hc horient hpTop hqTop hpq wp wq ψ hwp hwq
    have hqSmooth : Tq wq ∈ S :=
      (mem_smoothSurfaceTraceSubmodule c hc horient hqTop hq (Tq wq)).mpr
        ⟨wq, ⟨ψ, hψ, hwq⟩, rfl⟩
    have hL₁ := surface_mixed_energy_low_endpoint hp hq hpTop hqTop hpq c hc horient
      hinner root hroot g₁ σp₁ σq₁ hσp₁ hσq₁ hposp₁ hposq₁ ρ hρ wp wq hw id hsl hlo
    have hL₂ := surface_mixed_energy_low_endpoint hp hq hpTop hqTop hpq c hc horient
      hinner root hroot g₂ σp₂ σq₂ hσp₂ hσq₂ hposp₂ hposq₂ ρ hρ wp wq hw id hsl hlo
    rw [show (fun v : Vq => surfaceBulk hpTop c hc horient g₁ σp₁ ρ hρ
        ((a).compatibleExponent hpTop hqTop hpq v) + surfaceBulk hqTop c hc horient g₁ σq₁ ρ hρ v) =
        _ from horder₁, htrace] at hL₁
    rw [show (fun v : Vq => surfaceBulk hpTop c hc horient g₂ σp₂ ρ hρ
        ((a).compatibleExponent hpTop hqTop hpq v) + surfaceBulk hqTop c hc horient g₂ σq₂ ρ hρ v) =
        _ from horder₂, htrace] at hL₂
    change Tendsto (fun s : ℝ => (s ^ p.toReal)⁻¹ * M₁ (s • Tq wq))
      (𝓝[>] (0 : ℝ)) (𝓝 (P₁ f)) at hL₁
    change Tendsto (fun s : ℝ => (s ^ p.toReal)⁻¹ * M₂ (s • Tq wq))
      (𝓝[>] (0 : ℝ)) (𝓝 (P₂ f)) at hL₂
    exact tendsto_nhds_unique hL₁ (hL₂.congr fun s => by rw [heq (Tq wq) hqSmooth s])
  · refine Continuous.ext_on
      (dense_smoothSurfaceTraceSubmodule c hc horient hqTop hq hinner)
      (surfaceReducedEnergy_continuous_for_recovery hq hqTop c hc horient hinner root hroot
        g₁ σq₁ hσq₁ hposq₁ ρ hρ)
      (surfaceReducedEnergy_continuous_for_recovery hq hqTop c hc horient hinner root hroot
        g₂ σq₂ hσq₂ hposq₂ ρ hρ) ?_
    intro f hf
    obtain ⟨wq, _, htrace⟩ := (mem_smoothSurfaceTraceSubmodule c hc horient hqTop hq f).mp hf
    have hL₁ := surface_mixed_energy_high_endpoint hp hq hpTop hqTop hpq c hc horient
      hinner root hroot g₁ σp₁ σq₁ hσp₁ hσq₁ hposp₁ hposq₁ ρ hρ wq id hsh hhi
    have hL₂ := surface_mixed_energy_high_endpoint hp hq hpTop hqTop hpq c hc horient
      hinner root hroot g₂ σp₂ σq₂ hσp₂ hσq₂ hposp₂ hposq₂ ρ hρ wq id hsh hhi
    rw [show (fun v : Vq => surfaceBulk hpTop c hc horient g₁ σp₁ ρ hρ
        ((a).compatibleExponent hpTop hqTop hpq v) + surfaceBulk hqTop c hc horient g₁ σq₁ ρ hρ v) =
        _ from horder₁, htrace] at hL₁
    rw [show (fun v : Vq => surfaceBulk hpTop c hc horient g₂ σp₂ ρ hρ
        ((a).compatibleExponent hpTop hqTop hpq v) + surfaceBulk hqTop c hc horient g₂ σq₂ ρ hρ v) =
        _ from horder₂, htrace] at hL₂
    change Tendsto (fun s : ℝ => (s ^ q.toReal)⁻¹ * M₁ (s • f)) atTop (𝓝 (Q₁ f)) at hL₁
    change Tendsto (fun s : ℝ => (s ^ q.toReal)⁻¹ * M₂ (s • f)) atTop (𝓝 (Q₂ f)) at hL₂
    exact tendsto_nhds_unique hL₁ (hL₂.congr fun s => by rw [heq f hf s])

include hp hinner root hroot in
set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option backward.isDefEq.respectTransparency false in
/-- Equal measured mixed currents on smooth voltages and tests determine
equal pure currents on the complete smaller and larger trace spaces. -/
theorem surface_pure_current_eq_of_mixedCurrent_eq_on_smooth
    (hlt : p < q)
    (g₁ g₂ : SurfaceMetricInCharts c) (σp₁ σq₁ σp₂ σq₂ : M → ℝ)
    (hσp₁ : Continuous σp₁) (hσq₁ : Continuous σq₁)
    (hσp₂ : Continuous σp₂) (hσq₂ : Continuous σq₂)
    (hposp₁ : ∀ x, 0 < σp₁ x) (hposq₁ : ∀ x, 0 < σq₁ x)
    (hposp₂ : ∀ x, 0 < σp₂ x) (hposq₂ : ∀ x, 0 < σq₂ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let M₁ := surfaceMixedReducedEnergy hpTop hq hqTop hpq c hc horient g₁ σp₁ σq₁ ρ hρ
    let M₂ := surfaceMixedReducedEnergy hpTop hq hqTop hpq c hc horient g₂ σp₂ σq₂ ρ hρ
    let S := smoothSurfaceTraceSubmodule c hc horient hqTop hq
    let P₁ := surfaceReducedEnergy hp hpTop c hc horient g₁ σp₁ ρ hρ
    let P₂ := surfaceReducedEnergy hp hpTop c hc horient g₂ σp₂ ρ hρ
    let Q₁ := surfaceReducedEnergy hq hqTop c hc horient g₁ σq₁ ρ hρ
    let Q₂ := surfaceReducedEnergy hq hqTop c hc horient g₂ σq₂ ρ hρ
    (∀ f ∈ S, ∀ k ∈ S, fderiv ℝ M₁ f k = fderiv ℝ M₂ f k) →
      fderiv ℝ P₁ = fderiv ℝ P₂ ∧ fderiv ℝ Q₁ = fderiv ℝ Q₂ := by
  intro M₁ M₂ S P₁ P₂ Q₁ Q₂ hdata
  have hrad₁ (f : Xq) : M₁ f = ∫ t in (0 : ℝ)..1, fderiv ℝ M₁ (t • f) f :=
    surfaceMixedReducedEnergy_eq_radial_integral hp hpTop hq hqTop hpq c hc horient
      hinner root hroot g₁ σp₁ σq₁ hσp₁ hσq₁ hposp₁ hposq₁ ρ hρ f
  have hrad₂ (f : Xq) : M₂ f = ∫ t in (0 : ℝ)..1, fderiv ℝ M₂ (t • f) f :=
    surfaceMixedReducedEnergy_eq_radial_integral hp hpTop hq hqTop hpq c hc horient
      hinner root hroot g₂ σp₂ σq₂ hσp₂ hσq₂ hposp₂ hposq₂ ρ hρ f
  have heq : Set.EqOn M₁ M₂ S := by
    intro f hf
    rw [hrad₁, hrad₂]
    exact intervalIntegral.integral_congr fun t _ => hdata (t • f) (S.smul_mem t hf) f hf
  obtain ⟨hP, hQ⟩ := surface_pure_energy_eq_of_mixedEnergy_eq_on_smooth
    hp hpTop hq hqTop hpq c hc horient hinner root hroot hlt
    g₁ g₂ σp₁ σq₁ σp₂ σq₂ hσp₁ hσq₁ hσp₂ hσq₂ hposp₁ hposq₁ hposp₂ hposq₂ ρ hρ heq
  exact ⟨congrArg (fderiv ℝ) hP, congrArg (fderiv ℝ) hQ⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceMixedReducedEnergy_eq_radial_integral
#print axioms PLaplaceGenus.surface_pure_energy_eq_of_mixedEnergy_eq_on_smooth

#print axioms PLaplaceGenus.surface_pure_current_eq_of_mixedCurrent_eq_on_smooth
