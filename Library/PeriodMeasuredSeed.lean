import PeriodPrivateArcs
import Proof.ExponentialPeriodSeed

noncomputable section

open Set MeasureTheory

namespace PLaplaceGenus.PeriodTopology

variable {K ι : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [Fintype ι]

/-- The checked seed consumes the actual push-forward arc measures of a
finite cycle family, once a private interval per cycle and a nonzero
continuous density on those intervals have been supplied. -/
theorem exists_exponential_periodSeed_of_privateIntervals
    (g : ι → Cycle K) (P : ∀ i, PrivateInterval g i) (D : ι → C(K, ℂ))
    (hD : ∀ i t, t ∈ Ioo (P i).a (P i).b → D i ((g i).extend t) ≠ 0) (target : ι → ℂ) :
    ∃ L : C(K, ℂ), ∀ j,
      (∫ x, Complex.exp (L x) * D j x ∂(g j).parameterMeasure) = target j := by
  obtain ⟨U, t, r, hU, hdis, hr, hsub, hmem, hsupp, hsep⟩ := exists_measured_periodArcs g P
  exact exists_exponential_period_seed_of_exclusive_arcs (fun j ↦ (g j).parameterMeasure)
    D U hU hdis (fun k ↦ (g k.1).extend (t k)) hmem hsupp
    (fun k ↦ hD k.1 (t k) ((hsub k ⟨sub_lt_self _ (hr k), lt_add_of_pos_right _ (hr k)⟩).1))
    hsep target

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.exists_exponential_periodSeed_of_privateIntervals
