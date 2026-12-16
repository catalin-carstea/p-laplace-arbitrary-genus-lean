import PeriodCycleMeasure

noncomputable section

open Set Filter Function MeasureTheory Metric Topology unitInterval
open scoped Topology

namespace PLaplaceGenus.PeriodTopology

variable {K ι : Type*} [TopologicalSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [Fintype ι]

/-- An injectively traversed interval which meets no other cycle. The
interval is strictly inside the unit parameter interval. -/
structure PrivateInterval (g : ι → Cycle K) (i : ι) where
  a : ℝ
  b : ℝ
  a_pos : 0 < a
  ab : a < b
  b_lt : b < 1
  injective : InjOn (g i).extend (Ioo a b)
  exclusive : ∀ t ∈ Ioo a b, ∀ j, j ≠ i → (g i).extend t ∉ range (g j).path

/-- Four disjoint open sets around disjoint positive-length pieces of
each actual cycle, for the exponential period seed. Other cycle measures
give each open set zero mass. -/
theorem exists_measured_periodArcs (g : ι → Cycle K) (P : ∀ i, PrivateInterval g i) :
    ∃ (U : ι × Fin 4 → Set K) (t : ι × Fin 4 → ℝ) (r : ι × Fin 4 → ℝ),
      (∀ k, IsOpen (U k)) ∧ Pairwise (fun k l ↦ Disjoint (U k) (U l)) ∧
      (∀ k, 0 < r k) ∧
      (∀ k, Ioo (t k - r k) (t k + r k) ⊆
        Ioo (P k.1).a (P k.1).b ∩ (g k.1).extend ⁻¹' U k) ∧
      (∀ k, (g k.1).extend (t k) ∈ U k) ∧
      (∀ k, (g k.1).extend (t k) ∈ (g k.1).parameterMeasure.support) ∧
      ∀ k j, j ≠ k.1 → (g j).parameterMeasure (U k) = 0 := by
  classical
  let step (i : ι) := ((P i).b - (P i).a) / 5
  let t (k : ι × Fin 4) := (P k.1).a + ((k.2.val : ℝ) + 1) * step k.1
  have hstep (i : ι) : 0 < step i := div_pos (sub_pos.mpr (P i).ab) (by norm_num)
  have ht (k : ι × Fin 4) : t k ∈ Ioo (P k.1).a (P k.1).b := by
    have hk0 : 0 ≤ (k.2.val : ℝ) := Nat.cast_nonneg _
    have hk3 : (k.2.val : ℝ) ≤ 3 := by exact_mod_cast (Nat.le_of_lt_succ k.2.isLt)
    refine ⟨lt_add_of_pos_right _ (mul_pos (by linarith) (hstep k.1)), ?_⟩
    have hm := mul_le_mul_of_nonneg_right (show (k.2.val : ℝ) + 1 ≤ 4 by linarith) (hstep k.1).le
    change (P k.1).a + ((k.2.val : ℝ) + 1) * step k.1 < (P k.1).b
    dsimp only [step] at hm ⊢
    linarith [(P k.1).ab]
  let x (k : ι × Fin 4) := (g k.1).extend (t k)
  have hxinj : Injective x := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    have hij : i = j := by
      by_contra hne
      apply (P i).exclusive _ (ht (i,k)) j (Ne.symm hne)
      change x (i,k) ∈ range (g j).path
      rw [h]
      exact (g j).extend_mem_range _
    subst j
    have he : t (i,k) = t (i,l) := (P i).injective (ht (i,k)) (ht (i,l)) h
    dsimp only [t, Prod.fst, Prod.snd] at he
    have hs := add_left_cancel he
    have hh := mul_right_cancel₀ (hstep i).ne' hs
    have hn : (k.val : ℝ) = l.val := add_right_cancel hh
    exact Prod.ext rfl (Fin.ext (by exact_mod_cast hn))
  obtain ⟨W, hW, hsep⟩ := (Set.finite_range x).t2_separation
  let bad (i : ι) := ⋃ j ∈ (Finset.univ.erase i), range (g j).path
  have hbad (i : ι) : IsClosed (bad i) := isClosed_biUnion_finset
    (fun j _ ↦ (isCompact_range (g j).path.continuous).isClosed)
  let U (k : ι × Fin 4) := W (x k) ∩ (bad k.1)ᶜ
  have hU (k : ι × Fin 4) : IsOpen (U k) := (hW (x k)).2.inter (hbad k.1).isOpen_compl
  have hxU (k : ι × Fin 4) : x k ∈ U k := by
    refine ⟨(hW (x k)).1, ?_⟩
    intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    obtain ⟨hji, hmem⟩ := mem_iUnion.mp hj
    exact (P k.1).exclusive _ (ht k) j (Finset.mem_erase.mp hji).1 hmem
  have hUdis : Pairwise (fun k l ↦ Disjoint (U k) (U l)) := by
    intro k l hkl
    exact (hsep (mem_range_self k) (mem_range_self l) (hxinj.ne hkl)).mono
      inter_subset_left inter_subset_left
  have hnbhd (k : ι × Fin 4) :
      Ioo (P k.1).a (P k.1).b ∩ (g k.1).extend ⁻¹' U k ∈ 𝓝 (t k) :=
    inter_mem (isOpen_Ioo.mem_nhds (ht k))
      ((g k.1).extend.continuous.continuousAt.eventually ((hU k).mem_nhds (hxU k)))
  choose r hr hsub using fun k ↦ Metric.mem_nhds_iff.mp (hnbhd k)
  refine ⟨U, t, r, hU, hUdis, hr, ?_, hxU, ?_, ?_⟩
  · intro k
    rw [← Real.ball_eq_Ioo]
    exact hsub k
  · intro k
    exact (g k.1).extend_mem_parameterSupport
      ⟨(P k.1).a_pos.trans (ht k).1, (ht k).2.trans (P k.1).b_lt⟩
  · intro k j hj
    apply (g j).parameterMeasure_null_of_disjoint (hU k)
    apply Set.disjoint_left.mpr
    intro z hz hzj
    exact hz.2 (mem_iUnion_of_mem j (mem_iUnion_of_mem
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) hzj))

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.exists_measured_periodArcs
