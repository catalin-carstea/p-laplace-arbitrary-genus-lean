import ParametricBorelCutoff
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

variable {E V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem norm_iteratedFDeriv_comp_of_norm_le_one
    {g : E → G} (hg : ContDiff ℝ ∞ g) (L : V →L[ℝ] E) (hL : ‖L‖ ≤ 1)
    (m : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ m (g ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ m g (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hg x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have hprod : (∏ _ : Fin m, ‖L‖) ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hL)
  simpa using mul_le_mul_of_nonneg_left hprod (norm_nonneg (iteratedFDeriv ℝ m g (L x)))

/-- A sequence of compactly supported smooth tangential coefficients
is the normal derivative tower at time zero of one jointly smooth function. -/
theorem exists_parametricEndpointJets [CompleteSpace V] (A : ℕ → E → V)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (hAc : ∀ j, HasCompactSupport (A j)) :
    ∃ u : ℝ × E → V, ContDiff ℝ ∞ u ∧
      ∀ m x, iteratedDeriv m (fun t ↦ u (t, x)) 0 = A m x := by
  choose C hC hbound using fun j ↦ (hAc j).exists_bound_iteratedFDeriv (hA j) j
  let geom (j : ℕ) : ℝ := (1 / 2) ^ j
  let δ (j : ℕ) := geom j / ((1 + C j) * (2 : ℝ)^j)
  have hgeom : Summable geom :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hδ (j : ℕ) : 0 < δ j := by
    dsimp [δ, geom]
    have := hC j
    positivity
  choose g hg hgc hgsmall hgjet using fun j ↦ exists_small_scalarEndpointJet j (hδ j)
  let term (j : ℕ) : ℝ × E → V := fun p ↦ g j p.1 • A j p.2
  have hterm (j : ℕ) : ContDiff ℝ ∞ (term j) :=
    ((hg j).comp contDiff_fst).smul ((hA j).comp contDiff_snd)
  have hb (m j : ℕ) (hmj : m < j) (p : ℝ × E) :
      ‖iteratedFDeriv ℝ m (term j) p‖ ≤ geom j := by
    have hprod := norm_iteratedFDeriv_smul_le ((hg j).comp
      (ContinuousLinearMap.fst ℝ ℝ E).contDiff)
      ((hA j).comp (ContinuousLinearMap.snd ℝ ℝ E).contDiff) p
      (n := m) (by simp : (m : ℕ∞ω) ≤ ∞)
    refine hprod.trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * δ j * (1 + C j) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsmall := (norm_iteratedFDeriv_comp_of_norm_le_one (hg j)
          (ContinuousLinearMap.fst ℝ ℝ E) (ContinuousLinearMap.norm_fst_le ..) i p).trans
          (hgsmall j i (hi'.trans_lt hmj) p.1)
        have hlarge := (norm_iteratedFDeriv_comp_of_norm_le_one (hA j)
          (ContinuousLinearMap.snd ℝ ℝ E) (ContinuousLinearMap.norm_snd_le ..) (m - i) p).trans
          (hbound j _ ((Nat.sub_le m i).trans hmj.le) p.2)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _))
          (hlarge.trans (by linarith)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hδ j).le)
      _ = (2 : ℝ)^m * δ j * (1 + C j) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose m
      _ ≤ geom j := by
        have hn : 0 ≤ 1 + C j := by linarith [hC j]
        calc
          _ ≤ (2 : ℝ)^j * δ j * (1 + C j) := by gcongr; norm_num
          _ = geom j := by
            dsimp [δ]
            field_simp [show 1 + C j ≠ 0 by linarith [hC j]]
  let u : ℝ × E → V := fun p ↦ ∑' j, term j p
  have hu : ContDiff ℝ ∞ u := by
    apply contDiff_tsum_of_eventually (v := fun _ ↦ geom) hterm (fun _ _ ↦ hgeom)
    intro m _
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop m] with j hj
    exact hb m j hj
  refine ⟨u, hu, ?_⟩
  intro m x
  let line (j : ℕ) (t : ℝ) := g j t • A j x
  have hline (j : ℕ) : ContDiff ℝ ∞ (line j) := (hg j).smul_const _
  have hlineC (j : ℕ) : HasCompactSupport (line j) :=
    (hgc j).smul_right
  choose D _ hD using fun r j : ℕ ↦ (hlineC j).exists_bound_iteratedFDeriv (hline j) r
  let Q (r j : ℕ) : ℝ := if r < j then geom j else D r j
  have hQ (r : ℕ) : Summable (Q r) := by
    apply hgeom.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop r] with j hrj
    simp only [Q, ite_eq_left hrj]
  have hlinBound (r j : ℕ) (t : ℝ) : ‖iteratedFDeriv ℝ r (line j) t‖ ≤ Q r j := by
    by_cases hrj : r < j
    · simp only [Q, ite_eq_left hrj]
      change ‖iteratedFDeriv ℝ r (fun t ↦ g j t • A j x) t‖ ≤ geom j
      rw [iteratedFDeriv_smul_const_apply ((hg j).of_le (by simp)).contDiffAt]
      have hgm := hgsmall j r hrj t
      have hA0 := hbound j 0 (Nat.zero_le _) x
      rw [norm_iteratedFDeriv_zero] at hA0
      have hm := (mul_le_mul hgm (hA0.trans (by linarith)) (norm_nonneg _) (hδ j).le)
      change ‖(iteratedFDeriv ℝ r (g j) t).smulRight (A j x)‖ ≤ geom j
      rw [ContinuousMultilinearMap.norm_smulRight]
      refine hm.trans ?_
      have hfac : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
      dsimp [δ]
      have hC' : 0 < 1 + C j := by linarith [hC j]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (mul_pos hC' (by positivity))).2
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (show C j ≤ 1 + C j by linarith).trans
        (le_mul_of_one_le_right hC'.le hfac)
    · simpa only [Q, ite_eq_right hrj] using hD r j r le_rfl t
  have hd : iteratedFDeriv ℝ m (fun t ↦ u (t, x)) 0 = ∑' j, iteratedFDeriv ℝ m (line j) 0 :=
    iteratedFDeriv_tsum_apply hline (fun r _ ↦ hQ r)
      (fun r j x _ ↦ hlinBound r j x) (by simp) 0
  have hj : iteratedDeriv m (fun t ↦ u (t, x)) 0 = ∑' j, iteratedDeriv m (line j) 0 := by
    simp only [iteratedDeriv_eq_equiv_comp, Function.comp_apply]
    rw [hd]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) V).symm.toContinuousLinearEquiv.map_tsum
  rw [hj]
  have hex (j : ℕ) : iteratedDeriv m (line j) 0 = if m = j then A j x else 0 := by
    unfold line
    rw [iteratedDeriv_smul_const ((hg j).of_le (by simp)).contDiffAt, hgjet j m]
    split_ifs <;> simp
  simp only [hex]
  simpa only [eq_comm] using (tsum_ite_eq m (fun j ↦ A j x))

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.exists_parametricEndpointJets
