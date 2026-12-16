import SurfaceDevelopingChartLp
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section

set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 215000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory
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
/-- Ordinary Euclidean chart reading is a bounded real-linear map from
adapted-area L². Its value is the actual chart pullback, with the exact
inverse square root of the chart density floor as a norm bound. -/
theorem exists_surfaceDeveloping_chartReadL2
    (j : ι) {O : Set M} {Ω : Set E} (hΩ : MeasurableSet Ω) (hΩD : Ω ⊆ (c j).domain)
    (hΩO : (c j).coordinates.symm '' Ω ⊆ O) {m : ℝ} (hm : 0 < m)
    (hmFloor : ∀ q ∈ Ω, m ≤ surfaceDevelopingAreaDensity κ (c j) q) :
    ∃ L : Lp ℝ 2 (νs O) →L[ℝ] Lp ℝ 2 (νe Ω), ‖L‖ ≤ (Real.sqrt m)⁻¹ ∧
      ∀ u : Lp ℝ 2 (νs O), (L u : E → ℝ) =ᵐ[νe Ω] (u : M → ℝ) ∘ (c j).coordinates.symm := by
  let F := (c j).coordinates.symm
  have hComp {v : M → ℝ} (hv : MemLp v 2 (νs O)) :=
    surfaceDeveloping_memLp_chartRead c hc horient κ hκ hImm ρ hρ j hΩ hΩD hΩO hv hm hmFloor
  have hEq {v w : M → ℝ} (hv : MemLp v 2 (νs O)) (hw : MemLp w 2 (νs O))
      (he : v =ᵐ[νs O] w) : (v ∘ F) =ᵐ[νe Ω] w ∘ F := by
    have hNull : v - w =ᵐ[νs O] 0 := he.mono fun x hx => by simp [hx]
    have hN := (hComp (hv.sub hw)).2
    rw [(eLpNorm_eq_zero_iff (by norm_num)).mpr hNull, mul_zero] at hN
    have hN' := (eLpNorm_eq_zero_iff (by norm_num)).mp (le_antisymm hN bot_le)
    filter_upwards [hN'] with q hq
    exact sub_eq_zero.mp hq
  let read (u : Lp ℝ 2 (νs O)) := (hComp (Lp.memLp u)).1.toLp ((u : M → ℝ) ∘ F)
  have read_ae (u : Lp ℝ 2 (νs O)) :
      (read u : E → ℝ) =ᵐ[νe Ω] (u : M → ℝ) ∘ F := (hComp (Lp.memLp u)).1.coeFn_toLp
  let L₀ : Lp ℝ 2 (νs O) →ₗ[ℝ] Lp ℝ 2 (νe Ω) :=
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
  let b := ((ENNReal.ofReal m)⁻¹) ^ ((1 / (2 : ℝ≥0∞)).toReal)
  have hb : b.toReal = (Real.sqrt m)⁻¹ := by
    have h₂ : (1 / (2 : ℝ≥0∞)).toReal = (1 / (2 : ℝ)) := by norm_num
    dsimp only [b]
    rw [h₂, ← ENNReal.ofReal_inv_of_pos hm,
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hm.le) (by norm_num),
      ← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_inv]
  have hbfin : b ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne')
  have hn (u : Lp ℝ 2 (νs O)) : ‖L₀ u‖ ≤ (Real.sqrt m)⁻¹ * ‖u‖ := by
    change ‖read u‖ ≤ _
    dsimp only [read]
    rw [Lp.norm_toLp]
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hbfin (Lp.memLp u).eLpNorm_lt_top.ne)
      (hComp (Lp.memLp u)).2
    rw [ENNReal.toReal_mul, hb, ← Lp.norm_def] at hh
    exact hh
  exact ⟨L₀.mkContinuous _ hn, L₀.mkContinuous_norm_le (by positivity) hn, read_ae⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceDeveloping_chartReadL2
