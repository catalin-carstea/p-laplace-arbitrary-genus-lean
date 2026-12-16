import WeightedSecondField
import HolomorphicInterpolation

/-!
# Step (i): finitely many holomorphic functions with no common critical point on `M`

From Lemma 4 (`exists_holomorphic_simpleZero`: a function holomorphic near `M` with a simple zero
at a prescribed point) and compactness of `M`: finitely many functions `g l`, holomorphic near
`M`, whose differentials have no common zero on `M`. Hence `ρ = ∑ |g l|²` is strictly
subharmonic on `M` (`ChartSubharmonicFamily`).

* `deriv_chart_ne_zero_of_ne_zero` : nonvanishing of the chart derivative does not depend on the
  chart.
* `chartSubharmonicFamily_of_simpleZeros` : `ChartSubharmonicFamily F M`.
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι} [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

/-- **Chart independence of a nonzero derivative.** If `g` is holomorphic at `y` in chart `j`
with nonzero derivative there, its derivative in any other chart `i` containing `y` is nonzero. -/
theorem deriv_chart_ne_zero_of_ne_zero {g : Y → ℂ} {y : Y} {i j : ι}
    (hi : y ∈ (F.chart i).source) (hj : y ∈ (F.chart j).source)
    (hd : DifferentiableAt ℂ (g ∘ (F.chart j).symm) (F.chart j y))
    (hne : deriv (g ∘ (F.chart j).symm) (F.chart j y) ≠ 0) :
    deriv (fun z => g ((F.chart i).symm z)) (F.chart i y) ≠ 0 := by
  set z := F.chart i y
  have hz : z ∈ F.overlap i j := by
    refine ⟨(F.chart i).map_source hi, ?_⟩
    rw [mem_preimage, (F.chart i).left_inv hi]; exact hj
  have hTz : F.transition i j z = F.chart j y := by
    simp only [transition, z, (F.chart i).left_inv hi]
  have hev : (fun z => g ((F.chart i).symm z)) =ᶠ[𝓝 z]
      (g ∘ (F.chart j).symm) ∘ F.transition i j := by
    filter_upwards [(F.isOpen_overlap i j).mem_nhds hz] with w hw
    simp only [Function.comp_apply, F.symm_transition hw]
  rw [hev.deriv_eq, deriv_comp z (hTz ▸ hd) (F.differentiableAt_transition hz), hTz]
  exact mul_ne_zero hne (F.deriv_transition_ne_zero hz)

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- A function holomorphic at `y` in some chart of the family is continuous at `y`. -/
theorem continuousAt_of_holAt {g : Y → ℂ} {y : Y} {j : ι} (hj : y ∈ (F.chart j).source)
    (hd : DifferentiableAt ℂ (g ∘ (F.chart j).symm) (F.chart j y)) : ContinuousAt g y := by
  have hev : (g ∘ (F.chart j).symm) ∘ F.chart j =ᶠ[𝓝 y] g := by
    filter_upwards [(F.chart j).open_source.mem_nhds hj] with w hw
    simp only [Function.comp_apply, (F.chart j).left_inv hw]
  exact (hd.continuousAt.comp ((F.chart j).continuousAt hj)).congr hev

variable [T2Space Y] [SigmaCompactSpace Y] [ConnectedSpace Y] [Fintype ι]

/-- **Step (i).** Let `F` cover a compact `K` with `Kᶜ ≠ ∅`, and let `M` be compact inside a
preconnected open `Ω ⊆ interior K` with `Ω \ M ≠ ∅`. Then there are finitely many functions
holomorphic near `M` whose differentials have no common zero on `M`:
`ChartSubharmonicFamily F M`. -/
theorem chartSubharmonicFamily_of_simpleZeros {K Ω M : Set Y} (hK : IsCompact K)
    (hKc : (Kᶜ).Nonempty) (hFK : F.covers K) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ interior K)
    (hΩc : IsPreconnected Ω) (hMΩ : M ⊆ Ω) (hM' : (Ω \ M).Nonempty) (hM : IsCompact M) :
    ChartSubharmonicFamily F M := by
  have hMK : M ⊆ K := fun y hy => interior_subset (hΩK (hMΩ hy))
  -- one function with a simple zero at each point of `M`
  have hex : ∀ p : M, ∃ (G : Y → ℂ) (V : Set Y), IsOpen V ∧ M ⊆ V ∧ V ⊆ Ω ∧
      (∀ y ∈ V, F.HolAt G y) ∧ F.SimpleZero G p ∧ ∀ y ∈ V, y ≠ p → G y ≠ 0 := fun p =>
    exists_holomorphic_simpleZero hK hKc hFK hΩ hΩK hΩc hMΩ hM' p.2
  choose G V hVo hMV _hVΩ hGhol hGz _hG0 using hex
  have hsrc : ∀ p : M, ∃ j, (p : Y) ∈ (F.chart j).source := fun p => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hFK (hMK p.2))
    exact ⟨j, F.coreSet_subset_source j hj⟩
  choose jc hjc using hsrc
  -- the open sets where the derivative of `G p` (in the chart `jc p`) is nonzero
  set W : M → Set Y := fun p => (F.chart (jc p)).source ∩ F.chart (jc p) ⁻¹'
    ({z | z ∈ F.openSlice (V p) (jc p) ∧
      deriv (G p ∘ (F.chart (jc p)).symm) z ≠ 0}) with hWdef
  have hdiffO : ∀ (p : M) (j : ι), DifferentiableOn ℂ (fun z => G p ((F.chart j).symm z))
      (F.openSlice (V p) j) := by
    intro p j z hz
    have h := hGhol p _ hz.2 j ((F.chart j).map_target hz.1)
    rw [(F.chart j).right_inv hz.1] at h
    exact h.differentiableWithinAt
  have hWo : ∀ p, IsOpen (W p) := by
    intro p
    have hO := isOpen_openSlice (F := F) (hVo p) (jc p)
    have hc : ContinuousOn (deriv (G p ∘ (F.chart (jc p)).symm)) (F.openSlice (V p) (jc p)) :=
      ((hdiffO p (jc p)).deriv hO).continuousOn
    exact (F.chart (jc p)).continuousOn.isOpen_inter_preimage (F.chart (jc p)).open_source
      (hc.isOpen_inter_preimage hO isOpen_compl_singleton)
  have hpW : ∀ p : M, (p : Y) ∈ W p := by
    intro p
    have hps := hjc p
    refine ⟨hps, ⟨(F.chart (jc p)).map_source hps, ?_⟩, ?_⟩
    · show (F.chart (jc p)).symm (F.chart (jc p) p) ∈ V p
      rw [(F.chart (jc p)).left_inv hps]; exact hMV p p.2
    · exact (hGz p).2 (jc p) hps
  obtain ⟨t, ht⟩ := hM.elim_finite_subcover W hWo fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hpW _⟩
  -- index the finite family by `Fin n`
  set e := t.equivFin
  set g : Fin t.card → Y → ℂ := fun l => G (e.symm l)
  set O : ι → Set ℂ := fun i => F.openSlice (⋂ l, V (e.symm l)) i
  have hVi : IsOpen (⋂ l, V (e.symm l)) := isOpen_iInter_of_finite fun l => hVo _
  have hMVi : M ⊆ ⋂ l, V (e.symm l) := fun y hy => mem_iInter.2 fun l => hMV _ hy
  refine ⟨t.card, g, O, fun i => isOpen_openSlice hVi i,
    fun i z hz => ⟨F.core_subset_target i hz.1, hMVi hz.2⟩, fun l y hy => ?_,
    fun l i => (hdiffO (e.symm l) i).mono fun z hz => ⟨hz.1, mem_iInter.1 hz.2 l⟩,
    fun i z hz => ?_⟩
  · -- continuity on `M`
    have hys := hjc ⟨y, hy⟩
    have hd := hGhol (e.symm l) y (hMV _ hy) (jc ⟨y, hy⟩) hys
    exact (continuousAt_of_holAt hys hd).continuousWithinAt
  · -- no common critical point
    have hzt : z ∈ (F.chart i).target := F.core_subset_target i hz.1
    set y := (F.chart i).symm z
    have hyM : y ∈ M := hz.2
    have hyi : y ∈ (F.chart i).source := (F.chart i).map_target hzt
    obtain ⟨p, hpt, hyW⟩ := mem_iUnion₂.1 (ht hyM)
    set l := e ⟨p, hpt⟩
    have hel : (e.symm l : M) = p := by simp [l]
    refine ⟨l, ?_⟩
    have hyp : y ∈ W p := hyW
    obtain ⟨hyj, hzO, hne⟩ := hyp
    have hd : DifferentiableAt ℂ (G p ∘ (F.chart (jc p)).symm) (F.chart (jc p) y) :=
      hGhol p y (by simpa [(F.chart (jc p)).left_inv hyj] using hzO.2) (jc p) hyj
    have h := deriv_chart_ne_zero_of_ne_zero (g := G p) hyi hyj hd hne
    rw [(F.chart i).right_inv hzt] at h
    simpa [g, hel] using h

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.deriv_chart_ne_zero_of_ne_zero
#print axioms PLaplaceGenus.HolChartFamily.continuousAt_of_holAt
#print axioms PLaplaceGenus.HolChartFamily.chartSubharmonicFamily_of_simpleZeros
