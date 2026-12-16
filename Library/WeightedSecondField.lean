import WeightedSecondBound

/-!
# Step (ii): the conductivity field of a real solution as Lemma 7 data

For real functions `u, s` on the surface `Y`, smooth in the charts over an open `N ⊇ X`, the chart
readings `A = s ∂u` and `∂̄A`, cut off outside `N` (`conductivityFieldForm`,
`conductivityFieldDbar`), are a `(1,0)`-form and a `(1,1)`-form for the chart family. If `u`
solves `div (s² ∇u) = 0` (in the form `s Δu + 2 ∇s · ∇u = 0`) on the core slices of `X`, they give
`RealComponentData` (`realComponentData_of_solution`), with the constant `c` from compactness
(`exists_conductivity_constant`).
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology ComplexConjugate Laplacian

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}

/-- The chart reading of a real function. -/
def chartRead (F : HolChartFamily Y ι) (u : Y → ℝ) (i : ι) : ℂ → ℝ :=
  fun z => u ((F.chart i).symm z)

/-- The chart reading `s u_z` of the conductivity field `A = s ∂u`. -/
def conductivityFieldRaw (F : HolChartFamily Y ι) (s u : Y → ℝ) (i : ι) : ℂ → ℂ :=
  fun z => (F.chartRead s i z : ℂ) * dz (fun w => (F.chartRead u i w : ℂ)) z

/-- `A = s ∂u` in the charts, cut off outside `N`. -/
def conductivityFieldForm (F : HolChartFamily Y ι) (N : Set Y) (s u : Y → ℝ) :
    ι → ℂ → ℂ :=
  fun i => (F.openSlice N i).indicator (F.conductivityFieldRaw s u i)

/-- `∂̄A` in the charts, cut off outside `N`. -/
def conductivityFieldDbar (F : HolChartFamily Y ι) (N : Set Y) (s u : Y → ℝ) :
    ι → ℂ → ℂ :=
  fun i => (F.openSlice N i).indicator (dzbar (F.conductivityFieldRaw s u i))

variable {F : HolChartFamily Y ι}

theorem mem_openSlice_transition_iff {N : Set Y} {i j : ι} {z : ℂ} (hz : z ∈ F.overlap i j) :
    F.transition i j z ∈ F.openSlice N j ↔ z ∈ F.openSlice N i := by
  simp only [openSlice, mem_inter_iff, mem_preimage, F.symm_transition hz]
  exact ⟨fun h => ⟨hz.1, h.2⟩, fun h => ⟨F.transition_mem_target hz, h.2⟩⟩

theorem chartRead_transition (s : Y → ℝ) {i j : ι} {z : ℂ} (hz : z ∈ F.overlap i j) :
    F.chartRead s j (F.transition i j z) = F.chartRead s i z := by
  simp only [chartRead, F.symm_transition hz]

theorem coreSlice_subset_openSlice {X N : Set Y} (hXN : X ⊆ N) (i : ι) :
    F.coreSlice X i ⊆ F.openSlice N i :=
  fun _ hz => ⟨F.core_subset_target i hz.1, hXN hz.2⟩

theorem interiorSlice_subset_openSlice {X N : Set Y} (hXN : X ⊆ N) (i : ι) :
    F.interiorSlice X i ⊆ F.openSlice N i :=
  fun _ hz => ⟨hz.1, hXN (interior_subset hz.2)⟩

variable [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {N : Set Y} {s u : Y → ℝ}

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem contDiffOn_conductivityFieldRaw (hN : IsOpen N)
    (hu : ∀ i, ContDiffOn ℝ ∞ (fun z => (F.chartRead u i z : ℂ)) (F.openSlice N i))
    (hs : ∀ i, ContDiffOn ℝ ∞ (F.chartRead s i) (F.openSlice N i)) (i : ι) :
    ContDiffOn ℝ ∞ (F.conductivityFieldRaw s u i) (F.openSlice N i) :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn (hs i)).mul
    (contDiffOn_dz (hu i) (isOpen_openSlice hN i))

/-- The transformation law of `s u_z` at a point of an overlap over `N`. -/
theorem conductivityFieldRaw_law (hN : IsOpen N)
    (hu : ∀ i, ContDiffOn ℝ ∞ (fun z => (F.chartRead u i z : ℂ)) (F.openSlice N i))
    {i j : ι} {z : ℂ} (hz : z ∈ F.overlap i j) (hzN : z ∈ F.openSlice N i) :
    F.conductivityFieldRaw s u i z =
      F.conductivityFieldRaw s u j (F.transition i j z) * deriv (F.transition i j) z := by
  have hTN : F.transition i j z ∈ F.openSlice N j := (mem_openSlice_transition_iff hz).2 hzN
  have hUd : DifferentiableAt ℝ (fun w => (F.chartRead u j w : ℂ)) (F.transition i j z) :=
    ((hu j).contDiffAt ((isOpen_openSlice hN j).mem_nhds hTN)).differentiableAt (by simp)
  have hev : (fun w => (F.chartRead u i w : ℂ)) =ᶠ[𝓝 z]
      (fun w => (F.chartRead u j w : ℂ)) ∘ F.transition i j := by
    filter_upwards [(F.isOpen_overlap i j).mem_nhds hz] with w hw
    simp only [Function.comp_apply, chartRead_transition u hw]
  simp only [conductivityFieldRaw]
  rw [dz_congr hev, dz_comp hUd (F.differentiableAt_transition hz), chartRead_transition s hz]
  ring

/-- The transformation law of `∂̄(s u_z)` at a point of an overlap over `N`. -/
theorem dzbar_conductivityFieldRaw_law (hN : IsOpen N)
    (hu : ∀ i, ContDiffOn ℝ ∞ (fun z => (F.chartRead u i z : ℂ)) (F.openSlice N i))
    (hs : ∀ i, ContDiffOn ℝ ∞ (F.chartRead s i) (F.openSlice N i))
    {i j : ι} {z : ℂ} (hz : z ∈ F.overlap i j) (hzN : z ∈ F.openSlice N i) :
    dzbar (F.conductivityFieldRaw s u i) z =
      dzbar (F.conductivityFieldRaw s u j) (F.transition i j z) * deriv (F.transition i j) z *
        conj (deriv (F.transition i j) z) := by
  have hTN : F.transition i j z ∈ F.openSlice N j := (mem_openSlice_transition_iff hz).2 hzN
  have hAd : DifferentiableAt ℝ (F.conductivityFieldRaw s u j) (F.transition i j z) :=
    ((contDiffOn_conductivityFieldRaw hN hu hs j).contDiffAt
      ((isOpen_openSlice hN j).mem_nhds hTN)).differentiableAt (by simp)
  have hev : F.conductivityFieldRaw s u i =ᶠ[𝓝 z]
      fun w => F.conductivityFieldRaw s u j (F.transition i j w) *
        deriv (F.transition i j) w := by
    filter_upwards [(F.isOpen_overlap i j).mem_nhds hz,
      (isOpen_openSlice hN i).mem_nhds hzN] with w hw hwN
    exact conductivityFieldRaw_law hN hu hw hwN
  have hT := F.differentiableAt_transition hz
  have hT' := F.differentiableAt_deriv_transition hz
  have hcomp : DifferentiableAt ℝ (fun w => F.conductivityFieldRaw s u j (F.transition i j w)) z :=
    hAd.comp z (hT.restrictScalars ℝ)
  rw [dzbar_congr hev, dzbar_mul hcomp (hT'.restrictScalars ℝ),
    dzbar_eq_zero_of_differentiableAt hT']
  have hc : dzbar (fun w => F.conductivityFieldRaw s u j (F.transition i j w)) z =
      conj (deriv (F.transition i j) z) *
        dzbar (F.conductivityFieldRaw s u j) (F.transition i j z) :=
    dzbar_comp (f := F.conductivityFieldRaw s u j) hAd hT
  rw [hc]
  ring

theorem conductivityFieldForm_mem (hN : IsOpen N)
    (hu : ∀ i, ContDiffOn ℝ ∞ (fun z => (F.chartRead u i z : ℂ)) (F.openSlice N i)) :
    F.conductivityFieldForm N s u ∈ F.formSpace 1 0 := by
  intro i j z hz
  simp only [conductivityFieldForm, pow_one, pow_zero, mul_one]
  by_cases hzN : z ∈ F.openSlice N i
  · rw [indicator_of_mem hzN, indicator_of_mem ((mem_openSlice_transition_iff hz).2 hzN)]
    exact conductivityFieldRaw_law hN hu hz hzN
  · rw [indicator_of_notMem hzN,
      indicator_of_notMem (fun h => hzN ((mem_openSlice_transition_iff hz).1 h)), zero_mul]

theorem conductivityFieldDbar_mem (hN : IsOpen N)
    (hu : ∀ i, ContDiffOn ℝ ∞ (fun z => (F.chartRead u i z : ℂ)) (F.openSlice N i))
    (hs : ∀ i, ContDiffOn ℝ ∞ (F.chartRead s i) (F.openSlice N i)) :
    F.conductivityFieldDbar N s u ∈ F.formSpace 1 1 := by
  intro i j z hz
  simp only [conductivityFieldDbar, pow_one]
  by_cases hzN : z ∈ F.openSlice N i
  · rw [indicator_of_mem hzN, indicator_of_mem ((mem_openSlice_transition_iff hz).2 hzN)]
    exact dzbar_conductivityFieldRaw_law hN hu hs hz hzN
  · rw [indicator_of_notMem hzN,
      indicator_of_notMem (fun h => hzN ((mem_openSlice_transition_iff hz).1 h)), zero_mul,
      zero_mul]

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- **The constant `c`** (`‖s_z‖ ≤ c s` on the core slices of `X`) by compactness. -/
theorem exists_conductivity_constant [Fintype ι] [T2Space Y] {X : Set Y} (hX : IsCompact X)
    (hN : IsOpen N) (hXN : X ⊆ N)
    (hs : ∀ i, ContDiffOn ℝ ∞ (F.chartRead s i) (F.openSlice N i)) (hs0 : ∀ p ∈ N, 0 < s p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, ∀ z ∈ F.coreSlice X i,
      ‖dz (fun w => (F.chartRead s i w : ℂ)) z‖ ≤ c * F.chartRead s i z := by
  have hpos : ∀ i, ∀ z ∈ F.coreSlice X i, 0 < F.chartRead s i z := fun i z hz =>
    hs0 _ (hXN hz.2)
  have hcont : ∀ i, ContinuousOn
      (fun z => ‖dz (fun w => (F.chartRead s i w : ℂ)) z‖ / F.chartRead s i z)
      (F.coreSlice X i) := by
    intro i
    have hS : ContDiffOn ℝ ∞ (fun w => (F.chartRead s i w : ℂ)) (F.openSlice N i) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hs i)
    refine ContinuousOn.div ?_ ?_ fun z hz => (hpos i z hz).ne'
    · exact ((contDiffOn_dz hS (isOpen_openSlice hN i)).continuousOn.mono
        (coreSlice_subset_openSlice hXN i)).norm
    · exact (hs i).continuousOn.mono (coreSlice_subset_openSlice hXN i)
  obtain ⟨c, hc0, hc⟩ := exists_bound_coreSlices hX hcont
  refine ⟨c, hc0, fun i z hz => ?_⟩
  have h := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hc i z hz))
  rwa [div_le_iff₀ (hpos i z hz)] at h

/-- **Step (ii): Lemma 7 data for a real solution.** Let `u, s : Y → ℝ` be smooth in the charts
over an open `N ⊇ X ⊇ M`, `s > 0` on `N`, `‖s_z‖ ≤ c s` and `s Δu + 2 ∇s · ∇u = 0` on the core
slices of `X`. If `Φ ≥ 0` is continuous on `M` and reads `|s u_z| e^{m - τ h}` in the charts over
`interior M`, then `RealComponentData F X M m h τ c Φ` holds, with `A = s ∂u` cut off outside
`N`. -/
theorem realComponentData_of_solution {X M : Set Y} (hN : IsOpen N) (hXN : X ⊆ N)
    (hMX : M ⊆ X)
    (hu : ∀ i, ContDiffOn ℝ ∞ (fun z => (F.chartRead u i z : ℂ)) (F.openSlice N i))
    (hs : ∀ i, ContDiffOn ℝ ∞ (F.chartRead s i) (F.openSlice N i)) (hs0 : ∀ p ∈ N, 0 < s p)
    {c : ℝ} (hsc : ∀ i, ∀ z ∈ F.coreSlice X i,
      ‖dz (fun w => (F.chartRead s i w : ℂ)) z‖ ≤ c * F.chartRead s i z)
    (hdiv : ∀ i, ∀ z ∈ F.coreSlice X i,
      (F.chartRead s i z : ℂ) * Δ (fun w => (F.chartRead u i w : ℂ)) z +
        2 * ((fderiv ℝ (F.chartRead s i) z 1 : ℂ) *
            fderiv ℝ (fun w => (F.chartRead u i w : ℂ)) z 1 +
          (fderiv ℝ (F.chartRead s i) z I : ℂ) *
            fderiv ℝ (fun w => (F.chartRead u i w : ℂ)) z I) = 0)
    {m h : ι → ℂ → ℝ} {τ : ℝ} {Φ : Y → ℝ} (hΦc : ContinuousOn Φ M) (hΦ0 : ∀ p, 0 ≤ Φ p)
    (hΦA : ∀ i, ∀ z ∈ F.coreOpenSlice (interior M) i,
      Φ ((F.chart i).symm z) =
        ‖F.conductivityFieldRaw s u i z‖ * Real.exp (m i z - τ * h i z)) :
    RealComponentData F X M m h τ c Φ := by
  have hraw := contDiffOn_conductivityFieldRaw hN hu hs
  have hdraw : ∀ i, ContDiffOn ℝ ∞ (dzbar (F.conductivityFieldRaw s u i)) (F.openSlice N i) :=
    fun i => contDiffOn_dzbar (hraw i) (isOpen_openSlice hN i)
  have hcN := fun i => coreSlice_subset_openSlice (F := F) hXN i
  have hiN := fun i => interiorSlice_subset_openSlice (F := F) hXN i
  have hoN : ∀ i, F.coreOpenSlice (interior M) i ⊆ F.openSlice N i := fun i z hz =>
    ⟨hz.2.1, hXN (hMX (interior_subset hz.2.2))⟩
  have haeq : ∀ i, ∀ z ∈ F.openSlice N i,
      F.conductivityFieldForm N s u i z = F.conductivityFieldRaw s u i z := fun i z hz =>
    indicator_of_mem hz _
  have hdeq : ∀ i, ∀ z ∈ F.openSlice N i,
      F.conductivityFieldDbar N s u i z = dzbar (F.conductivityFieldRaw s u i) z :=
    fun i z hz => indicator_of_mem hz _
  refine ⟨F.conductivityFieldForm N s u, F.conductivityFieldDbar N s u,
    conductivityFieldDbar_mem hN hu hs, conductivityFieldForm_mem hN hu,
    fun i => ((hdraw i).continuousOn.mono (hcN i)).congr fun z hz => hdeq i z (hcN i hz),
    fun i => ((hraw i).continuousOn.mono (hcN i)).congr fun z hz => haeq i z (hcN i hz),
    fun i => (((hdraw i).of_le (by simp)).mono (hiN i)).congr fun z hz => hdeq i z (hiN i hz),
    fun i => (((hraw i).of_le (by simp)).mono (hiN i)).congr fun z hz => haeq i z (hiN i hz),
    fun i z hz => ?_, fun i z hz => ?_, hΦc, hΦ0, fun i z hz => ?_⟩
  · rw [haeq i z (hcN i hz), hdeq i z (hcN i hz)]
    have hzo : F.openSlice N i ∈ 𝓝 z := (isOpen_openSlice hN i).mem_nhds (hcN i hz)
    exact conductivity_field_bound
      (((hs i).contDiffAt hzo).differentiableAt (by simp)) (hs0 _ (hXN hz.2)) (hsc i z hz)
      (((hu i).contDiffAt hzo).of_le (by simp)) (hdiv i z hz)
  · rw [hdeq i z (hoN i hz)]
    refine dzbar_congr ?_
    filter_upwards [(isOpen_openSlice hN i).mem_nhds (hoN i hz)] with w hw
    exact haeq i w hw
  · rw [haeq i z (hoN i hz)]
    exact hΦA i z hz

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.conductivityFieldRaw_law
#print axioms PLaplaceGenus.HolChartFamily.dzbar_conductivityFieldRaw_law
#print axioms PLaplaceGenus.HolChartFamily.conductivityFieldForm_mem
#print axioms PLaplaceGenus.HolChartFamily.conductivityFieldDbar_mem
#print axioms PLaplaceGenus.HolChartFamily.exists_conductivity_constant
#print axioms PLaplaceGenus.HolChartFamily.realComponentData_of_solution
