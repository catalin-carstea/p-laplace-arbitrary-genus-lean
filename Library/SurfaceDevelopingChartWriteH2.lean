import SurfaceDevelopingChartWriteL2
import WolffH2ChartMap
import WolffRelativeSobolevExtensionL
import WolffChartSobolevGraphNorm

noncomputable section

set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart Wolff
local notation "E" => ChartPlane

-- Unified-env adaptation: shortcut instances (Mathlib 2ddf59c search for the product
-- `Lp × ChartSobolevProduct U 2` times out); each is `inferInstance`, so definitionally the same.
local instance (U : Opens E) : NormedAddCommGroup (AffineSobolevSpace U 2) := inferInstance
local instance (U : Opens E) : NormedSpace ℝ (AffineSobolevSpace U 2) := inferInstance
local instance (U : Opens E) : Module ℝ (AffineSobolevSpace U 2) := inferInstance

variable {M ι F : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))

local notation "ν" D => (Measure.restrict (surfaceDevelopingAreaMeasure c κ ρ) D)

include hc horient hκ hImm hρ in
private theorem surfaceChart_pullback_ae_eq_of_memLp {D : Set M} (i : ι)
    {U : Opens E} (hU : (U : Set E) ⊆ (c i).domain)
    (hUD : (c i).coordinates.symm '' (U : Set E) ⊆ D)
    {u v : M → ℝ} (hu : MemLp u 2 (ν D)) (hv : MemLp v 2 (ν D))
    (he : u =ᵐ[ν D] v) :
    u ∘ (c i).coordinates.symm =ᵐ[(volume : Measure E).restrict U] v ∘ (c i).coordinates.symm := by
  obtain ⟨m, hm, hmFloor⟩ := exists_surfaceDevelopingAreaDensity_floor c hc κ hκ hImm i
  have hFloor (q : E) (hq : q ∈ U) : m ≤ surfaceDevelopingAreaDensity κ (c i) q :=
    hmFloor q ((c i).domain_subset_coordinateClosure (hc i) (hU hq))
  have hZero : u - v =ᵐ[ν D] 0 := he.mono fun x hx => sub_eq_zero.mpr hx
  have hN := (surfaceDeveloping_memLp_chartRead c hc horient κ hκ hImm ρ hρ i
    U.isOpen.measurableSet hU hUD (hu.sub hv) hm hFloor).2
  rw [(eLpNorm_eq_zero_iff (by norm_num)).mpr hZero, mul_zero] at hN
  have hNZ := (eLpNorm_eq_zero_iff (by norm_num)).mp (le_antisymm hN bot_le)
  exact hNZ.mono fun q hq => sub_eq_zero.mp hq

include hc horient hκ hImm hρ in
/-- Write one supported H² forcing patch onto the surface and all its
overlapping target charts. The physical value is written once, so the
chart outputs constitute a single compatible graph section. -/
theorem surfaceDeveloping_exists_chartWriteH2Graph
    {D : Set M} (j : ι) (B : Opens E)
    (hB : (B : Set E) ⊆ (c j).domain)
    (hBD : (c j).coordinates.symm '' (B : Set E) ⊆ D)
    (U : ι → Opens E) (hU : ∀ i, (U i : Set E) ⊆ (c i).domain)
    (hUD : ∀ i, (c i).coordinates.symm '' (U i : Set E) ⊆ D)
    (J : ∀ i, Lp ℝ 2 (ν D) →L[ℝ] ChartValue (U i))
    (hJ : ∀ i u, (J i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (U i)]
      (u : M → ℝ) ∘ (c i).coordinates.symm)
    (V : ι → Opens E) (hVU : ∀ i, V i ≤ U i)
    (Φ : ι → E → E) (G : ∀ i, H2ChartMap (V i) B (Φ i))
    (hOverlap : ∀ i q, q ∈ U i →
      (q ∈ V i ↔ (c i).coordinates.symm q ∈ (c j).coordinates.symm '' (B : Set E)))
    (hΦ : ∀ i q, q ∈ V i → Φ i q = (c j).coordinates ((c i).coordinates.symm q))
    (K₀ : Set E) (K : ι → Set E) (hK : ∀ i, IsClosed (K i))
    (hKV : ∀ i, (U i : Set E) ∩ K i ⊆ V i)
    (hSupportOverlap : ∀ i q, q ∈ V i → q ∉ K i → Φ i q ∉ K₀)
    (P : F →L[ℝ] AffineSobolevSpace B 2)
    (hP : ∀ f, ∀ᵐ x ∂((volume : Measure E).restrict B), x ∉ K₀ → Wkp.value 2 (P f) x = 0) :
    ∃ (C : ℝ) (L : F →L[ℝ] ChartSobolevGraph U 2 J), 0 ≤ C ∧
      (∀ f, ((L f).val.1 : M → ℝ) =ᵐ[ν D]
        ((c j).coordinates.symm '' (B : Set E)).indicator
          ((Wkp.value 2 (P f) : E → ℝ) ∘ (c j).coordinates)) ∧
      ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → ∀ f,
        chartSobolevGraphNormSq h (L f) ≤ C * semiclassicalWkpNormSq h 2 (P f) := by
  classical
  let W := (c j).coordinates.symm '' (B : Set E)
  obtain ⟨m, hm, hmCeil⟩ := exists_surfaceDevelopingAreaDensity_ceiling c hc κ hκ j
  have hCeil (q : E) (hq : q ∈ B) : surfaceDevelopingAreaDensity κ (c j) q ≤ m :=
    hmCeil q ((c j).domain_subset_coordinateClosure (hc j) (hB hq))
  have hWrite := exists_surfaceDeveloping_chartWriteL2_zeroExtend c hc horient κ hκ hImm ρ hρ
    j B.isOpen.measurableSet hB hBD hm.le hCeil
  refine Exists.elim hWrite (fun Write hWr => ?_)
  let T : F →L[ℝ] Lp ℝ 2 (ν D) := Write.comp ((Wkp.valueL 2).comp P)
  have hT (f : F) : (T f : M → ℝ) =ᵐ[ν D]
      W.indicator ((Wkp.value 2 (P f) : E → ℝ) ∘ (c j).coordinates) :=
    hWr.2 (Wkp.value 2 (P f))
  choose C Q hC hQvalue hQbound using fun i => (G i).exists_pullbackL
  let A (i : ι) : F →L[ℝ] AffineSobolevSpace (V i) 2 := (Q i).comp P
  have hA (i : ι) (f : F) : ∀ᵐ x ∂((volume : Measure E).restrict (V i)),
      x ∉ K i → Wkp.value 2 (A i f) x = 0 := by
    have hp : (Wkp.value 2 (P f) : E → ℝ) =ᵐ[(volume : Measure E).restrict B]
        K₀.indicator (Wkp.value 2 (P f) : E → ℝ) := by
      filter_upwards [hP f] with x hx
      by_cases hxK : x ∈ K₀
      · rw [indicator_of_mem hxK]
      · rw [indicator_of_notMem hxK, hx hxK]
    have hPulled := (G i).pullback_ae_eq hp
    filter_upwards [hQvalue i (P f), hPulled, ae_restrict_mem (V i).isOpen.measurableSet]
      with x hxQ hxP hxV hxK
    change Wkp.value 2 (Q i (P f)) x = 0
    rw [hxQ]
    change Wkp.value 2 (P f) (Φ i x) = K₀.indicator (Wkp.value 2 (P f) : E → ℝ) (Φ i x) at hxP
    rw [Function.comp_apply, hxP, indicator_of_notMem (hSupportOverlap i x hxV hxK)]
  choose Z hZvalue hZbound using fun i =>
    exists_Wkp_relative_zeroExtensionL (hVU i) (hK i) (hKV i) 2 (A i) (hA i)
  let L₀ : F →L[ℝ] Lp ℝ 2 (ν D) × ChartSobolevProduct U 2 :=
    T.prod (ContinuousLinearMap.pi Z)
  have hGraph (f : F) : L₀ f ∈ ChartSobolevGraph U 2 J := by
    apply mem_chartSobolevGraph_iff.mpr
    intro i
    change Wkp.value 2 (Z i f) = J i (T f)
    let g : M → ℝ := W.indicator ((Wkp.value 2 (P f) : E → ℝ) ∘ (c j).coordinates)
    have hgp : MemLp g 2 (ν D) := (memLp_congr_ae (hT f)).mp (Lp.memLp (T f))
    have hPull := surfaceChart_pullback_ae_eq_of_memLp c hc horient κ hκ hImm ρ hρ i
      (hU i) (hUD i) (Lp.memLp (T f)) hgp (hT f)
    have hQ : (Wkp.value 2 (A i f) : E → ℝ) =ᵐ[
        ((volume : Measure E).restrict (U i)).restrict (V i)]
        (Wkp.value 2 (P f) : E → ℝ) ∘ Φ i := by
      rw [Measure.restrict_restrict_of_subset (hVU i)]
      exact hQvalue i (P f)
    have hind := (ae_eq_restrict_iff_indicator_ae_eq (V i).isOpen.measurableSet).mp hQ
    have hEq : (V i : Set E).indicator ((Wkp.value 2 (P f) : E → ℝ) ∘ Φ i)
        =ᵐ[(volume : Measure E).restrict (U i)] g ∘ (c i).coordinates.symm := by
      filter_upwards [ae_restrict_mem (U i).isOpen.measurableSet] with q hq
      change (V i : Set E).indicator ((Wkp.value 2 (P f) : E → ℝ) ∘ Φ i) q =
        W.indicator ((Wkp.value 2 (P f) : E → ℝ) ∘ (c j).coordinates) ((c i).coordinates.symm q)
      by_cases hVq : q ∈ V i
      · have hW : (c i).coordinates.symm q ∈ W := (hOverlap i q hq).mp hVq
        rw [indicator_of_mem hVq, indicator_of_mem hW]
        change Wkp.value 2 (P f) (Φ i q) =
          Wkp.value 2 (P f) ((c j).coordinates ((c i).coordinates.symm q))
        rw [hΦ i q hVq]
      · have hW : (c i).coordinates.symm q ∉ W := fun h => hVq ((hOverlap i q hq).mpr h)
        rw [indicator_of_notMem hVq, indicator_of_notMem hW]
    exact Lp.ext ((hZvalue i f).trans (hind.trans (hEq.trans ((hJ i (T f)).trans hPull).symm)))
  let L := L₀.codRestrict (ChartSobolevGraph U 2 J) hGraph
  refine ⟨m + ∑ i, C i, L, add_nonneg hm.le (Finset.sum_nonneg fun i _ => hC i),
    hT, ?_⟩
  intro h hh h₁ f
  let S := semiclassicalWkpNormSq h 2 (P f)
  have hVal : ‖T f‖ ^ 2 ≤ m * S := by
    have hhW : ‖T f‖ ≤ Real.sqrt m * ‖Wkp.value 2 (P f)‖ :=
      Write.le_of_opNorm_le hWr.1 _
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hhW
    rw [mul_pow, Real.sq_sqrt hm.le] at hs
    have hv : ‖Wkp.value 2 (P f)‖ ^ 2 ≤ S := by
      dsimp only [S]
      rw [semiclassicalWkpNormSq_two, Wkp.value_succ, Wkp.value_one]
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))
    exact hs.trans (mul_le_mul_of_nonneg_left hv hm.le)
  have hChart (i : ι) : semiclassicalWkpNormSq h 2 (Z i f) ≤ C i * S :=
    (hZbound i h hh h₁ f).trans (hQbound i h hh h₁ (P f))
  change ‖T f‖ ^ 2 + ∑ i, semiclassicalWkpNormSq h 2 (Z i f) ≤ (m + ∑ i, C i) * S
  calc
    _ ≤ m * S + ∑ i, C i * S := add_le_add hVal (Finset.sum_le_sum fun i _ => hChart i)
    _ = _ := by rw [← Finset.sum_mul, add_mul]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDeveloping_exists_chartWriteH2Graph
