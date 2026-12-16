import SurfaceDirichletCompactReadings

noncomputable section

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 145000

open Filter Function Set TauCeti Metric
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

variable {M ι : Type*} [TopologicalSpace M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  (c : ι → RelativelyCompactSurfaceChart M) {α : ℝ≥0}

local notation "D₀" => SurfaceDirichletJets α c
local notation "H" => ChartPlane →L[ℝ] ChartPlane →L[ℝ] ℝ

local instance : NormedAddCommGroup D₀ :=
  normedAddCommGroup_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

local instance : NormedSpace ℝ D₀ :=
  normedSpace_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

local instance : SeminormedAddCommGroup H :=
  (ContinuousLinearMap.toNormedAddCommGroup : NormedAddCommGroup H).toSeminormedAddCommGroup

local instance {X : Type*} [TopologicalSpace X] :
    NormedAddCommGroup (BoundedContinuousFunction X H) :=
  @BoundedContinuousFunction.instNormedAddCommGroup X H _ ContinuousLinearMap.toNormedAddCommGroup

/-- On a finite atlas, short-distance local Hessian estimates suffice for a global a priori
estimate. The continuous Hessian supremum estimates every long-distance difference, and a
coefficient smaller than one absorbs the outer jet norm. -/
theorem exists_surfaceDirichlet_norm_le_of_near_pair_estimate
    (F : D₀ → ℝ) (hF : ∀ w, 0 ≤ F w) {A θ δ : ℝ}
    (hA : 0 ≤ A) (hθ₀ : 0 ≤ θ) (hθ : θ < 1) (hδ : 0 < δ)
    (hnear : ∀ w i (x y : (c i).coordinateClosure), dist x y ≤ δ →
      dist ((w.val i).val.2.2 x) ((w.val i).val.2.2 y) ≤
        (A * (F w + ‖surfaceDirichletContinuousReadingsL c w‖) + θ * ‖w‖) *
          dist x y ^ (α : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖w‖ ≤ C * (F w + ‖surfaceDirichletContinuousReadingsL c w‖) := by
  let B := 2 / δ ^ (α : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C := (1 + A + B) / (1 - θ)
  have hC : 0 ≤ C := div_nonneg (by positivity) (sub_nonneg.mpr hθ.le)
  refine ⟨C, hC, ?_⟩
  intro w
  let R := ‖surfaceDirichletContinuousReadingsL c w‖
  let T := F w + R
  let S := ((A + B) * T + θ * ‖w‖).toNNReal
  have hR : 0 ≤ R := norm_nonneg _
  have hT : 0 ≤ T := add_nonneg (hF w) hR
  have hS : (S : ℝ) = (A + B) * T + θ * ‖w‖ := Real.coe_toNNReal _ (by positivity)
  have hRchart (i : ι) : ‖surfaceDirichletContinuousReadingsL c w i‖ ≤ R :=
    norm_le_pi_norm (surfaceDirichletContinuousReadingsL c w) i
  have hU (i : ι) : ‖(w.val i).val.1‖ ≤ R :=
    (norm_fst_le (surfaceDirichletContinuousReadingsL c w i)).trans (hRchart i)
  have hD (i : ι) : ‖(w.val i).val.2.1‖ ≤ R :=
    (norm_fst_le (surfaceDirichletContinuousReadingsL c w i).2).trans
      ((norm_snd_le _).trans (hRchart i))
  have hH (i : ι) : ‖(w.val i).val.2.2.toBoundedContinuousFunction‖ ≤ R :=
    (norm_snd_le (surfaceDirichletContinuousReadingsL c w i).2).trans
      ((norm_snd_le _).trans (hRchart i))
  have hR_le_T : R ≤ T := le_add_of_nonneg_left (hF w)
  have hHolder (i : ι) : HolderWith S α (w.val i).val.2.2 := by
    rw [← holderOnWith_univ]
    apply HolderOnWith.of_dist_le
    intro x _ y _
    rw [hS]
    by_cases hxy : dist x y ≤ δ
    · refine (hnear w i x y hxy).trans ?_
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hB hT])
        (Real.rpow_nonneg dist_nonneg _)
    · have hpow : δ ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) :=
        Real.rpow_le_rpow hδ.le (le_of_lt (lt_of_not_ge hxy)) α.coe_nonneg
      have hδpow : 0 < δ ^ (α : ℝ) := Real.rpow_pos_of_pos hδ _
      let K := (w.val i).val.2.2
      have hnb (x : (c i).coordinateClosure) : ‖K x‖ ≤ R :=
        (K.toBoundedContinuousFunction.norm_coe_le_norm x).trans (hH i)
      have hdist : dist (K x) (K y) ≤ 2 * R := by
        rw [@dist_eq_norm _ ContinuousLinearMap.toSeminormedAddCommGroup, sub_eq_add_neg]
        exact (norm_add_le _ _).trans (by simpa only [norm_neg, two_mul] using add_le_add (hnb x) (hnb y))
      calc
        _ ≤ 2 * R := hdist
        _ ≤ 2 * T := mul_le_mul_of_nonneg_left hR_le_T (by norm_num)
        _ = B * T * δ ^ (α : ℝ) := by dsimp [B]; field_simp
        _ ≤ B * T * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hpow (mul_nonneg hB hT)
        _ ≤ ((A + B) * T + θ * ‖w‖) * dist x y ^ (α : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
          exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hT).trans
            (le_add_of_nonneg_right (mul_nonneg hθ₀ (norm_nonneg w)))
  have hHN (i : ι) : ‖(w.val i).val.2.2‖ ≤ R + (S : ℝ) :=
    HolderSpace.norm_le_of_norm_le_of_holderWith hR
      (fun x => ((w.val i).val.2.2.toBoundedContinuousFunction.norm_coe_le_norm x).trans (hH i))
      (hHolder i)
  have hwhole : ‖w‖ ≤ R + (S : ℝ) := by
    change ‖w.val‖ ≤ R + (S : ℝ)
    apply (pi_norm_le_iff_of_nonneg (add_nonneg hR S.coe_nonneg)).2
    intro i
    change ‖(w.val i).val‖ ≤ R + (S : ℝ)
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le ((hU i).trans (le_add_of_nonneg_right S.coe_nonneg))
      (max_le ((hD i).trans (le_add_of_nonneg_right S.coe_nonneg)) (hHN i))
  rw [hS] at hwhole
  have habs : ‖w‖ * (1 - θ) ≤ (1 + A + B) * T := by nlinarith
  change ‖w‖ ≤ ((1 + A + B) / (1 - θ)) * T
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sub_pos.mpr hθ)).2 habs

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceDirichlet_norm_le_of_near_pair_estimate
