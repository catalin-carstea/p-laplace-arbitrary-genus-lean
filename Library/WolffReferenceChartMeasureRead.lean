import SurfaceDevelopingChartReadL2
import WolffLpMeasureDomainTransfer
import WolffChartSobolevGraph

noncomputable section

open Set Filter Function MeasureTheory TopologicalSpace
open scoped ContDiff Manifold ENNReal

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Physical almost-everywhere equality for the developing area pulls
back to Lebesgue almost-everywhere equality in a fixed reference chart. -/
theorem referenceChart_ae_eq_comp
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ) (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (ρ : SmoothPartitionOfUnity ι I M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (i : ι) {O : Set M} {Ω : Set E} (hΩ : MeasurableSet Ω) (hΩD : Ω ⊆ (c i).domain)
    (hΩO : (c i).coordinates.symm '' Ω ⊆ O)
    {u v : M → ℝ} (hEq : u =ᵐ[(surfaceDevelopingAreaMeasure c κ ρ).restrict O] v) :
    (u ∘ (c i).coordinates.symm) =ᵐ[(volume : Measure E).restrict Ω] v ∘ (c i).coordinates.symm := by
  classical
  let ν := (volume : Measure E).restrict Ω
  let μ := surfaceDevelopingAreaMeasure c κ ρ
  let w := surfaceDevelopingBareChartDensity c κ i
  let F : E → M := (c i).coordinates.symm
  have hMap : μ.restrict (F '' Ω) = Measure.map F (ν.withDensity w) :=
    surfaceDevelopingAreaMeasure_restrict_chartImage c hc horient κ hκ hImm ρ hρ i hΩ hΩD
  have hF : AEMeasurable F (ν.withDensity w) :=
    (((c i).continuousOn_coordinateClosure_inverse.mono
      (hΩD.trans ((c i).domain_subset_coordinateClosure (hc i)))).aemeasurable hΩ).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hEqMap : u =ᵐ[Measure.map F (ν.withDensity w)] v :=
    hMap ▸ (hEq.filter_mono (ae_mono (Measure.restrict_mono_set μ hΩO)))
  obtain ⟨m,hm,hmFloor⟩ := exists_surfaceDevelopingAreaDensity_floor c hc κ hκ hImm i
  let m₀ := ENNReal.ofReal m
  have hFloor : ∀ᵐ q ∂ν, m₀ ≤ w q := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) hΩ] with q hq
    change ENNReal.ofReal m ≤ surfaceDevelopingBareChartDensity c κ i q
    rw [surfaceDevelopingBareChartDensity,piecewise_eq_of_mem _ _ _ (hΩD hq)]
    exact ENNReal.ofReal_le_ofReal (hmFloor q ((c i).domain_subset_coordinateClosure (hc i) (hΩD hq)))
  have hFloor' : m₀ • ν ≤ ν.withDensity w := by
    rw [← withDensity_const]
    exact withDensity_mono hFloor
  have hDom : ν ≤ m₀⁻¹ • ν.withDensity w := by
    have hmul : m₀⁻¹ • (m₀ • ν) ≤ m₀⁻¹ • ν.withDensity w := by gcongr
    rw [smul_smul,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top,
      one_smul] at hmul
    exact hmul
  exact (Measure.absolutelyContinuous_of_le_smul hDom).ae_eq (ae_eq_comp hF hEqMap)

/-- Changing the physical measure leaves the fixed chart value unchanged
when both chart maps use the same coordinate inverse. -/
theorem referenceChart_read_domination_compatible
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ) (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (ρ : SmoothPartitionOfUnity ι I M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (i : ι) {O : Set M} {Ω : Opens E} (hΩD : (Ω : Set E) ⊆ (c i).domain)
    (hΩO : (c i).coordinates.symm '' (Ω : Set E) ⊆ O)
    (ν : Measure M) {C : ℝ} (hC : 0 ≤ C)
    (hν : surfaceDevelopingAreaMeasure c κ ρ ≤ ENNReal.ofReal C • ν)
    (J : Lp ℝ 2 ((surfaceDevelopingAreaMeasure c κ ρ).restrict O) →L[ℝ] ChartValue Ω)
    (K : Lp ℝ 2 (ν.restrict O) →L[ℝ] ChartValue Ω)
    (hJ : ∀ u, (J u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      (u : M → ℝ) ∘ (c i).coordinates.symm)
    (hK : ∀ u, (K u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      (u : M → ℝ) ∘ (c i).coordinates.symm) :
    ∀ u, J (lpMeasureDominationRestrictL hC hν O u) = K u := by
  intro u
  apply Lp.ext
  have hEq := lpMeasureDominationRestrictL_apply_ae hC hν O u
  have hEq' := referenceChart_ae_eq_comp c hc horient κ hκ hImm ρ hρ i
    Ω.isOpen.measurableSet hΩD hΩO hEq
  exact (hJ _).trans (hEq'.trans (hK u).symm)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.referenceChart_ae_eq_comp
#print axioms PLaplaceGenus.Wolff.referenceChart_read_domination_compatible
