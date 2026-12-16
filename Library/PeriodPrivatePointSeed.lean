import PeriodMeasuredSeed

noncomputable section

open Set Filter Metric Topology MeasureTheory
open scoped Topology

namespace PLaplaceGenus.PeriodTopology

variable {K ι : Type*} [TopologicalSpace K] [T2Space K]
  [Fintype ι]

/-- A private point with a locally injective parameter supplies the full
private interval. The parameter neighborhood may carry any additional
open condition. -/
theorem exists_privateInterval_of_point (g : ι → Cycle K) (i : ι)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hpoint : ∀ j, j ≠ i → (g i).extend t ∉ range (g j).path)
    {W : Set ℝ} (hW : W ∈ 𝓝 t) (hinj : InjOn (g i).extend W) :
    ∃ P : PrivateInterval g i, Ioo P.a P.b ⊆ W := by
  classical
  let bad := ⋃ j ∈ Finset.univ.erase i, range (g j).path
  have hc : IsClosed bad := isClosed_biUnion_finset
    (fun j _ => (isCompact_range (g j).path.continuous).isClosed)
  have hb : (g i).extend t ∉ bad := by
    intro h
    obtain ⟨j, h⟩ := mem_iUnion.mp h
    obtain ⟨hj, hx⟩ := mem_iUnion.mp h
    exact hpoint j (Finset.mem_erase.mp hj).1 hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hW (inter_mem (isOpen_Ioo.mem_nhds ht)
      ((g i).extend.continuous.continuousAt.preimage_mem_nhds (hc.isOpen_compl.mem_nhds hb))))
  let a := t - r / 2
  let b := t + r / 2
  have ha : a ∈ ball t r := by
    rw [Real.ball_eq_Ioo]
    constructor <;> dsimp only [a] <;> linarith
  have hb' : b ∈ ball t r := by
    rw [Real.ball_eq_Ioo]
    constructor <;> dsimp only [b] <;> linarith
  have hab : Ioo a b ⊆ ball t r := by
    rw [Real.ball_eq_Ioo]
    refine Ioo_subset_Ioo ?_ ?_ <;> dsimp only [a, b] <;> linarith
  have hW' : Ioo a b ⊆ W := fun _ h => (hsub (hab h)).1
  refine ⟨⟨a, b, (hsub ha).2.1.1, by dsimp only [a, b]; linarith,
    (hsub hb').2.1.2, hinj.mono hW', ?_⟩, hW'⟩
  intro s hs j hj hx
  exact (hsub (hab hs)).2.2 (mem_iUnion_of_mem j (mem_iUnion_of_mem
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) hx))

/-- It suffices for each cycle to have an interior private regular arc
through one point where its readout is nonzero. Coincidence of the cycles
elsewhere is allowed. -/
theorem exists_exponential_periodSeed_of_privatePoints [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    (g : ι → Cycle K) (D : ι → C(K, ℂ))
    (t : ι → ℝ) (ht : ∀ i, t i ∈ Ioo 0 1)
    (hpoint : ∀ i j, j ≠ i → (g i).extend (t i) ∉ range (g j).path)
    (hlocal : ∀ i, ∃ W ∈ 𝓝 (t i), InjOn (g i).extend W)
    (hn : ∀ i, D i ((g i).extend (t i)) ≠ 0) (target : ι → ℂ) :
    ∃ L : C(K, ℂ), ∀ j,
      (∫ x, Complex.exp (L x) * D j x ∂(g j).parameterMeasure) = target j := by
  classical
  have hprivate (i : ι) : ∃ P : PrivateInterval g i, ∀ s ∈ Ioo P.a P.b, D i ((g i).extend s) ≠ 0 := by
    obtain ⟨W, hW, hinj⟩ := hlocal i
    let A := {s : ℝ | D i ((g i).extend s) ≠ 0}
    have hAc : Continuous (fun s => D i ((g i).extend s)) :=
      (D i).continuous.comp (g i).extend.continuous
    have hA : A ∈ 𝓝 (t i) :=
      hAc.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (hn i))
    obtain ⟨P, hP⟩ := exists_privateInterval_of_point g i (ht i) (hpoint i)
      (inter_mem hW hA) (hinj.mono inter_subset_left)
    exact ⟨P, fun s hs => (hP hs).2⟩
  choose P hP using hprivate
  exact exists_exponential_periodSeed_of_privateIntervals g P D hP target

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.exists_privateInterval_of_point
#print axioms PLaplaceGenus.PeriodTopology.exists_exponential_periodSeed_of_privatePoints
