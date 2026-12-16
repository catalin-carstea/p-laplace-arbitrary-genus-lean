import ChartPlanarCaller

/-!
# A compact neighbourhood of `K` on which the chart readings of `hY` have simple `c₀`-points

`HolChartFamily.exists_good_compact` : for `hY` holomorphic in the charts of a finite family `F`
and a compact `K ⊆ interior X` at whose core points no chart reading of `hY` has a multiple
`c₀`-point or an identically vanishing derivative, there is a compact `L₀` with
`K ⊆ interior L₀ ⊆ L₀ ⊆ interior X` with the same property at the core points over `L₀`. (The
bad core points form a compact set: multiple `c₀`-points are a closed condition, and by the
identity theorem so is the local vanishing of the derivative.)
-/

open Set Filter Function Complex
open scoped Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] [LocallyCompactSpace Y]
  {ι : Type*} [Fintype ι] {F : HolChartFamily Y ι}

/-- The core points of chart `i` at which the chart reading `h` of `hY` has a multiple `c₀`-point
or a locally vanishing derivative. -/
def badCore (F : HolChartFamily Y ι) (hY : Y → ℂ) (c₀ : ℂ) (i : ι) : Set ℂ :=
  (F.core i ∩ {z | deriv (F.ofFun hY i) z = 0 ∧ F.ofFun hY i z = c₀}) ∪
    (F.core i ∩ {z | deriv (F.ofFun hY i) =ᶠ[𝓝 z] 0})

theorem isCompact_badCore {hY : Y → ℂ} {c₀ : ℂ}
    (hhY : ∀ j, DifferentiableOn ℂ (F.ofFun hY j) (F.chart j).target) (i : ι) :
    IsCompact (F.badCore hY c₀ i) := by
  have ho := (F.chart i).open_target
  have hd := (hhY i).deriv ho
  have hcore := F.isCompact_core i
  have hsub := F.core_subset_target i
  refine IsCompact.union ?_ ?_
  · refine hcore.of_isClosed_subset ?_ inter_subset_left
    have h1 : ContinuousOn (deriv (F.ofFun hY i)) (F.core i) := hd.continuousOn.mono hsub
    have h2 : ContinuousOn (F.ofFun hY i) (F.core i) := (hhY i).continuousOn.mono hsub
    have := (h1.prodMk h2).preimage_isClosed_of_isClosed hcore.isClosed
      (isClosed_singleton (x := ((0 : ℂ), c₀)))
    convert this using 1
    ext z
    simp [Prod.ext_iff]
  · refine hcore.of_isClosed_subset ?_ inter_subset_left
    refine isClosed_of_closure_subset fun z hz => ?_
    have hzc : z ∈ F.core i := closure_minimal inter_subset_left hcore.isClosed hz
    refine ⟨hzc, ?_⟩
    have han : AnalyticAt ℂ (deriv (F.ofFun hY i)) z :=
      hd.analyticAt (ho.mem_nhds (hsub hzc))
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    · obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
      obtain ⟨w, hwV, hw⟩ := mem_closure_iff.1 hz V hVo hzV
      by_cases hwz : w = z
      · subst hwz
        exact hw.2
      · exact (hV hwV hwz hw.2.self_of_nhds).elim
  
/-- **A compact neighbourhood with simple `c₀`-points.** -/
theorem exists_good_compact {X : Set Y} {hY : Y → ℂ} {c₀ : ℂ}
    (hhY : ∀ j, DifferentiableOn ℂ (F.ofFun hY j) (F.chart j).target) {K : Set Y}
    (hK : IsCompact K) (hKX : K ⊆ interior X)
    (hgood : ∀ i, ∀ z ∈ F.core i, (F.chart i).symm z ∈ K →
      (F.ofFun hY i z = c₀ → deriv (F.ofFun hY i) z ≠ 0) ∧
        ¬ (deriv (F.ofFun hY i) =ᶠ[𝓝 z] 0)) :
    ∃ L₀ : Set Y, IsCompact L₀ ∧ K ⊆ interior L₀ ∧ L₀ ⊆ interior X ∧
      (∀ i, ∀ z ∈ F.core i, (F.chart i).symm z ∈ L₀ → F.ofFun hY i z = c₀ →
        deriv (F.ofFun hY i) z ≠ 0) ∧
      (∀ i, ∀ z ∈ F.core i, (F.chart i).symm z ∈ L₀ →
        ¬ (deriv (F.ofFun hY i) =ᶠ[𝓝 z] 0)) := by
  set B : Set Y := ⋃ i, (F.chart i).symm '' F.badCore hY c₀ i with hBdef
  have hBc : IsCompact B := isCompact_iUnion fun i =>
    (isCompact_badCore hhY i).image_of_continuousOn ((F.chart i).continuousOn_symm.mono
      (union_subset (inter_subset_left.trans (F.core_subset_target i))
        (inter_subset_left.trans (F.core_subset_target i))))
  have hKB : K ⊆ interior X ∩ Bᶜ := fun y hy => by
    refine ⟨hKX hy, fun hyB => ?_⟩
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hyB
    rcases hz with hz | hz
    · exact (hgood i z hz.1 hy).1 hz.2.2 hz.2.1
    · exact (hgood i z hz.1 hy).2 hz.2
  obtain ⟨L₀, hL₀, hKL, hLU⟩ := exists_compact_between hK
    (isOpen_interior.inter hBc.isClosed.isOpen_compl) hKB
  refine ⟨L₀, hL₀, hKL, fun y hy => (hLU hy).1, fun i z hz hzL hzc hd => ?_,
    fun i z hz hzL hd => ?_⟩
  · exact (hLU hzL).2 (mem_iUnion.2 ⟨i, z, Or.inl ⟨hz, hd, hzc⟩, rfl⟩)
  · exact (hLU hzL).2 (mem_iUnion.2 ⟨i, z, Or.inr ⟨hz, hd⟩, rfl⟩)

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.exists_good_compact
