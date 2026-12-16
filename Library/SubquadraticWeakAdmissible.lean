import SubquadraticWeakLower

open Filter Matrix MeasureTheory NormedSpace Set
open scoped ENNReal NNReal Topology BigOperators

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 1800000 in
/-- A bounded moving family in a fixed trace fiber has an admissible weak
limit with conductivity energy bounded by the cap on its scaled remainders. -/
theorem exists_subquadratic_weak_admissible
    {ι X I V Y : Type*} [Fintype ι] [MeasurableSpace X] (μ : ι → Measure X)
    [∀ j, IsFiniteMeasure (μ j)] {l : Filter I} [NeBot l]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp₂ : p < 2)
    (T : V →L[ℝ] Y) (D : V →L[ℝ] ∀ j, Lp Plane p (μ j))
    (hRef : Function.Surjective (inclusionInDoubleDual ℝ T.ker))
    {C : ℝ≥0} (hcoercive : ∀ v, T v = 0 → ‖v‖ ≤ (C : ℝ) * ‖D v‖)
    (u w₀ : V) (w : I → V) (t : I → ℝ)
    (ht : Tendsto t l (𝓝[≠] 0)) (htrace : ∀ᶠ i in l, T (w i) = T w₀)
    {K M : ℝ} (hK : ∀ᶠ i in l, ∀ j, ‖D (w i) j‖ ≤ K)
    (hM : ∀ᶠ i in l, finiteScaledBregman μ (D u) (D (w i)) (t i) ≤ M)
    (hzero : ∀ j, Tendsto (fun i => ∫ x in {x | D u j x = 0},
      ‖D (w i) j x‖ ^ p.toReal ∂μ j) l (𝓝 0)) :
    ∃ v : V, T v = T w₀ ∧
      (∀ j, ∀ᵐ x ∂μ j, D u j x = 0 → D v j x = 0) ∧
      let Q (j : ι) (x : X) : ℝ := WithLp.ofLp (D v j x) ⬝ᵥ conductivity p.toReal 1
        (WithLp.ofLp (D u j x)) *ᵥ WithLp.ofLp (D v j x)
      (∀ j, Integrable (Q j) (μ j)) ∧ (∑ j, ∫ x, Q j x ∂μ j) ≤ M := by
  classical
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpTop : p ≠ ⊤ := ne_top_of_lt (hp₂.trans (ENNReal.ofNat_lt_top (n := 2)))
  let z (i : I) : T.ker := if hi : T (w i - w₀) = 0 then ⟨w i - w₀, hi⟩ else 0
  have hz : ∀ᶠ i in l, (z i : V) = w i - w₀ := by
    filter_upwards [htrace] with i hi
    have heq : T (w i - w₀) = 0 := by rw [map_sub, hi, sub_self]
    dsimp only [z]
    rw [dite_eq_left heq]
  have hzbound : ∀ᶠ i in l, ‖z i‖ ≤ (C : ℝ) * (max K 0 + ‖D w₀‖) := by
    filter_upwards [hK, hz] with i hi hzi
    have hD : ‖D (w i)‖ ≤ max K 0 := (pi_norm_le_iff_of_nonneg (le_max_right K 0)).mpr
      fun j => (hi j).trans (le_max_left K 0)
    calc
      ‖z i‖ ≤ (C : ℝ) * ‖D (z i : V)‖ := hcoercive _ (z i).property
      _ ≤ _ := by
        rw [hzi, map_sub]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left hD _)) C.coe_nonneg
  obtain ⟨z₀, l', hle, hne, hzlim⟩ := exists_weak_tendsto_subfilter_of_reflexive hRef z hzbound
  let : NeBot l' := hne
  let v := w₀ + (z₀ : V)
  have hTv : T v = T w₀ := by
    change T (w₀ + (z₀ : V)) = T w₀
    rw [map_add, show T (z₀ : V) = 0 from z₀.property, add_zero]
  have hvlim : Tendsto (toWeakSpace ℝ V ∘ w) l' (𝓝 (toWeakSpace ℝ V v)) := by
    have hsub := weak_tendsto_clm_comp hzlim T.ker.subtypeL
    have hc : Tendsto (fun _ : I => toWeakSpace ℝ V w₀) l' (𝓝 (toWeakSpace ℝ V w₀)) :=
      tendsto_const_nhds
    apply (hc.add hsub).congr'
    filter_upwards [hz.filter_mono hle] with i hi
    simp [Function.comp_def, hi]
  have hDw (j : ι) : Tendsto (toWeakSpace ℝ (Lp Plane p (μ j)) ∘ fun i => D (w i) j)
      l' (𝓝 (toWeakSpace ℝ (Lp Plane p (μ j)) (D v j))) :=
    weak_tendsto_clm_comp hvlim ((ContinuousLinearMap.proj j).comp D)
  let : MeasurableSpace Plane := borel Plane
  let : BorelSpace Plane := ⟨rfl⟩
  have hvzero (j : ι) : ∀ᵐ x ∂μ j, D u j x = 0 → D v j x = 0 :=
    ae_zero_on_of_weak_tendsto_of_mask_integral_tendsto_zero hp₀ hpTop
      ((Lp.stronglyMeasurable (D u j)).measurable (measurableSet_singleton 0))
      (hDw j) ((hzero j).mono_left hle)
  obtain ⟨hQ, hsum, _⟩ := finite_subquadratic_weak_lower_bound μ hp hp₂
    (D u) (D v) (D ∘ w) t (ht.mono_left hle) hDw (hK.filter_mono hle) (hM.filter_mono hle)
  exact ⟨v, hTv, hvzero, hQ, hsum⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_subquadratic_weak_admissible
