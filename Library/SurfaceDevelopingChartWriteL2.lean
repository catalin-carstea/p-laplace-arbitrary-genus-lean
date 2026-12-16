import SurfaceDevelopingChartWrite
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

noncomputable section

set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 215000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory TauCeti
open scoped ContDiff Manifold ENNReal

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))

local notation "νs" O => (Measure.restrict (surfaceDevelopingAreaMeasure c κ ρ) O)
local notation "νe" Ω => (Measure.restrict (volume : Measure E) Ω)

include hc horient hκ hImm hρ in
/-- Write an ordinary Euclidean L² value to its original physical sheet.
The upper adapted-density bound controls the operator norm. -/
theorem exists_surfaceDeveloping_chartWriteL2
    (j : ι) {Ω : Set E} (hΩ : MeasurableSet Ω) (hΩD : Ω ⊆ (c j).domain)
    {m : ℝ} (hm : 0 ≤ m) (hmCeil : ∀ q ∈ Ω, surfaceDevelopingAreaDensity κ (c j) q ≤ m) :
    let U := (c j).coordinates.symm '' Ω
    ∃ L : Lp ℝ 2 (νe Ω) →L[ℝ] Lp ℝ 2 (νs U), ‖L‖ ≤ Real.sqrt m ∧
      ∀ u : Lp ℝ 2 (νe Ω), (L u : M → ℝ) =ᵐ[νs U] (u : E → ℝ) ∘ (c j).coordinates := by
  intro U
  let F := (c j).coordinates
  have hComp {v : E → ℝ} (hv : MemLp v 2 (νe Ω)) :=
    surfaceDeveloping_memLp_chartWrite c hc horient κ hκ hImm ρ hρ j hΩ hΩD hv hmCeil
  have hEq {v w : E → ℝ} (hv : MemLp v 2 (νe Ω)) (hw : MemLp w 2 (νe Ω))
      (he : v =ᵐ[νe Ω] w) : (v ∘ F) =ᵐ[νs U] w ∘ F := by
    have hNull : v - w =ᵐ[νe Ω] 0 := he.mono fun x hx => by simp [hx]
    have hN := (hComp (hv.sub hw)).2
    rw [(eLpNorm_eq_zero_iff (by norm_num)).mpr hNull, mul_zero] at hN
    have hN' := (eLpNorm_eq_zero_iff (by norm_num)).mp (le_antisymm hN bot_le)
    filter_upwards [hN'] with q hq
    exact sub_eq_zero.mp hq
  let read (u : Lp ℝ 2 (νe Ω)) := (hComp (Lp.memLp u)).1.toLp ((u : E → ℝ) ∘ F)
  have read_ae (u : Lp ℝ 2 (νe Ω)) :
      (read u : M → ℝ) =ᵐ[νs U] (u : E → ℝ) ∘ F := (hComp (Lp.memLp u)).1.coeFn_toLp
  let L₀ : Lp ℝ 2 (νe Ω) →ₗ[ℝ] Lp ℝ 2 (νs U) :=
    { toFun := read
      map_add' := fun u v => by
        apply Lp.ext
        refine (read_ae (u + v)).trans ?_
        have ha := hEq (Lp.memLp (u + v)) ((Lp.memLp u).add (Lp.memLp v)) (Lp.coeFn_add u v)
        filter_upwards [ha, read_ae u, read_ae v, Lp.coeFn_add (read u) (read v)] with q hq hu hv hq'
        change (u + v) (F q) = (read u + read v) q
        change (u + v) (F q) = u (F q) + v (F q) at hq
        change (read u + read v) q = read u q + read v q at hq'
        rw [hq, hq', hu, hv]
        rfl
      map_smul' := fun a u => by
        apply Lp.ext
        refine (read_ae (a • u)).trans ?_
        have hs := hEq (Lp.memLp (a • u)) ((Lp.memLp u).const_smul a) (Lp.coeFn_smul a u)
        filter_upwards [hs, read_ae u, Lp.coeFn_smul a (read u)] with q hq hu hq'
        change (a • u) (F q) = (a • read u) q
        change (a • u) (F q) = a * u (F q) at hq
        change (a • read u) q = a * read u q at hq'
        rw [hq, hq', hu]
        rfl }
  let b := (ENNReal.ofReal m) ^ ((1 / (2 : ℝ≥0∞)).toReal)
  have hb : b.toReal = Real.sqrt m := by
    have h₂ : (1 / (2 : ℝ≥0∞)).toReal = (1 / (2 : ℝ)) := by norm_num
    dsimp only [b]
    rw [h₂, ENNReal.ofReal_rpow_of_nonneg hm (by norm_num), ← Real.sqrt_eq_rpow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hbfin : b ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hn (u : Lp ℝ 2 (νe Ω)) : ‖L₀ u‖ ≤ Real.sqrt m * ‖u‖ := by
    change ‖read u‖ ≤ _
    dsimp only [read]
    rw [Lp.norm_toLp]
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hbfin (Lp.memLp u).eLpNorm_lt_top.ne)
      (hComp (Lp.memLp u)).2
    rw [ENNReal.toReal_mul, hb, ← Lp.norm_def] at hh
    exact hh
  exact ⟨L₀.mkContinuous _ hn, L₀.mkContinuous_norm_le (by positivity) hn, read_ae⟩

include hc horient hκ hImm hρ in
/-- Write a chart forcing to a larger physical region, by zero
outside the chart patch. This step preserves the chart-write norm bound. -/
theorem exists_surfaceDeveloping_chartWriteL2_zeroExtend
    (j : ι) {Ω : Set E} (hΩ : MeasurableSet Ω) (hΩD : Ω ⊆ (c j).domain)
    {D : Set M} (hUD : (c j).coordinates.symm '' Ω ⊆ D)
    {m : ℝ} (hm : 0 ≤ m) (hmCeil : ∀ q ∈ Ω, surfaceDevelopingAreaDensity κ (c j) q ≤ m) :
    let U := (c j).coordinates.symm '' Ω
    ∃ L : Lp ℝ 2 (νe Ω) →L[ℝ] Lp ℝ 2 (νs D), ‖L‖ ≤ Real.sqrt m ∧
      ∀ u : Lp ℝ 2 (νe Ω), (L u : M → ℝ) =ᵐ[νs D]
        U.indicator ((u : E → ℝ) ∘ (c j).coordinates) := by
  intro U
  have hU : MeasurableSet U := (c j).measurableSet_coordinateInverse_image (hc j) hΩ hΩD
  obtain ⟨L, hLnorm, hL⟩ := exists_surfaceDeveloping_chartWriteL2 c hc horient κ hκ hImm ρ hρ
    j hΩ hΩD hm hmCeil
  let μ := surfaceDevelopingAreaMeasure c κ ρ
  let Z := extendByZeroLpₗᵢ (p := (2 : ℝ≥0∞)) (F := ℝ) ℝ μ hU.nullMeasurableSet hUD
  refine ⟨Z.toContinuousLinearMap.comp L, ?_, fun u => ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro u
    change ‖Z (L u)‖ ≤ _
    rw [LinearIsometry.norm_map]
    exact L.le_of_opNorm_le hLnorm u
  · change (Z (L u) : M → ℝ) =ᵐ[νs D] _
    refine (coeFn_extendByZeroLpₗᵢ ℝ hU.nullMeasurableSet hUD (L u)).trans ?_
    apply (ae_eq_restrict_iff_indicator_ae_eq hU).mp
    rw [Measure.restrict_restrict_of_subset hUD]
    exact hL u

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceDeveloping_chartWriteL2
#print axioms PLaplaceGenus.exists_surfaceDeveloping_chartWriteL2_zeroExtend
