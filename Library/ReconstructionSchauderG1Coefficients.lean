import ReconstructionSchauderG1Caccioppoli

/-!
# Reconstruction, G1: coefficient dictionary for Tau Ceti's estimates

The coefficients of G1 are operators `a q : Covector →L[ℝ] Covector` on `Fin 2 → ℝ` with the sup
norm; Tau Ceti's estimates use matrices on Euclidean space. With `A = rsMat ∘ a`:

* `rs_abs_dot_le`: `|η ⬝ (A ξ)| ≤ 2 ‖a‖ ‖η‖ ‖ξ‖`;
* `rs_uniformlyEllipticOn`: `λ`-ellipticity and the bound `Λ` give uniform ellipticity with
  constants `λ/4` and `2Λ⁺ + λ`;
* `rs_holder_matrixBilinearForm`: a `Λ`-Hölder field `a` gives a `2Λ`-Hölder field of bilinear
  forms;
* `rs_holder_neg_vec`: an `M`-Hölder field `f` gives the `2M`-Hölder field `-rsVec ∘ f`.
-/

noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace Matrix
open scoped NNReal ContDiff Topology InnerProductSpace

namespace PLaplaceGenus

open TauCeti TauCeti.PDE

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem rs_vec_ofLp (η : E) : rsVec (η : Fin 2 → ℝ) = η := rfl

theorem rs_norm_ofLp_le (η : E) : ‖(η : Fin 2 → ℝ)‖ ≤ ‖η‖ :=
  rs_norm_le_norm_vec (η : Fin 2 → ℝ)

theorem rs_dot_mat (T : Covector →L[ℝ] Covector) (η ξ : E) :
    (η : Fin 2 → ℝ) ⬝ᵥ (rsMat T *ᵥ (ξ : Fin 2 → ℝ)) = ⟪η, rsVec (T ξ)⟫_ℝ := by
  rw [rsMat_mulVec, rs_dot_eq_inner]

theorem rs_abs_dot_le (T : Covector →L[ℝ] Covector) (η ξ : E) :
    |(η : Fin 2 → ℝ) ⬝ᵥ (rsMat T *ᵥ (ξ : Fin 2 → ℝ))| ≤ 2 * ‖T‖ * ‖η‖ * ‖ξ‖ := by
  rw [rs_dot_mat]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 := rs_norm_vec_le (T ξ)
  have h2 := T.le_opNorm (ξ : Fin 2 → ℝ)
  have h3 := rs_norm_ofLp_le ξ
  have hT := norm_nonneg T
  have hη := norm_nonneg η
  calc ‖η‖ * ‖rsVec (T ξ)‖ ≤ ‖η‖ * (2 * (‖T‖ * ‖ξ‖)) := by
        gcongr
        exact h1.trans (by gcongr; exact h2.trans (by gcongr))
    _ = 2 * ‖T‖ * ‖η‖ * ‖ξ‖ := by ring

theorem rs_norm_matrixBilinearForm_le (T : Covector →L[ℝ] Covector) :
    ‖matrixBilinearForm (rsMat T)‖ ≤ 2 * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun η ξ => ?_
  rw [matrixBilinearForm_apply, Real.norm_eq_abs]
  exact rs_abs_dot_le T η ξ

theorem rsMat_sub (T S : Covector →L[ℝ] Covector) : rsMat (T - S) = rsMat T - rsMat S := by
  simp [rsMat, map_sub]

/-- Uniform ellipticity in Tau Ceti's sense. -/
theorem rs_uniformlyEllipticOn {a : ChartPlane → Covector →L[ℝ] Covector} {lam Lam : ℝ}
    {S : Set ChartPlane} (hlam : 0 < lam)
    (hell : ∀ q ∈ S, ∀ η : Covector, lam * ‖η‖ ^ 2 ≤ a q η ⬝ᵥ η)
    (hab : ∀ q ∈ S, ‖a q‖ ≤ Lam) :
    UniformlyEllipticOn S (fun q => rsMat (a q)) (lam / 4) (2 * Lam.toNNReal + lam) := by
  refine ⟨by positivity, by linarith [Lam.toNNReal.coe_nonneg], fun q hq => ⟨fun ξ => ?_,
    fun η ξ => ?_⟩⟩
  · rw [← matrixBilinearForm_self, matrixBilinearForm_apply, rsMat_mulVec, dotProduct_comm]
    have h1 := hell q hq (ξ : Fin 2 → ℝ)
    have h2 : ‖ξ‖ ≤ 2 * ‖(ξ : Fin 2 → ℝ)‖ := rs_norm_vec_le (ξ : Fin 2 → ℝ)
    have h3 : ‖ξ‖ ^ 2 ≤ 4 * ‖(ξ : Fin 2 → ℝ)‖ ^ 2 := by nlinarith [norm_nonneg ξ]
    nlinarith
  · refine (rs_abs_dot_le (a q) η ξ).trans ?_
    have h := (hab q hq).trans (Real.le_coe_toNNReal Lam)
    have hη := norm_nonneg η
    have hξ := norm_nonneg ξ
    have : 2 * ‖a q‖ ≤ 2 * Lam.toNNReal + lam := by linarith
    calc 2 * ‖a q‖ * ‖η‖ * ‖ξ‖ = (2 * ‖a q‖) * (‖η‖ * ‖ξ‖) := by ring
      _ ≤ (2 * Lam.toNNReal + lam) * (‖η‖ * ‖ξ‖) := by gcongr
      _ = _ := by ring

theorem rs_holder_matrixBilinearForm {a : ChartPlane → Covector →L[ℝ] Covector} {L β : ℝ≥0}
    {S : Set ChartPlane} (ha : HolderOnWith L β a S) :
    HolderOnWith (2 * L) β (fun q => matrixBilinearForm (rsMat (a q))) S :=
  HolderOnWith.of_dist_le fun x hx y hy => by
    rw [dist_eq_norm, ← matrixBilinearForm_sub, ← rsMat_sub]
    refine (rs_norm_matrixBilinearForm_le _).trans ?_
    rw [← dist_eq_norm]
    have := ha.dist_le hx hy
    push_cast
    linarith

theorem rs_holder_neg_vec {f : ChartPlane → Covector} {K β : ℝ≥0} {S : Set ChartPlane}
    (hf : HolderOnWith K β f S) :
    HolderOnWith (2 * K) β (fun q => -rsVec (f q)) S :=
  HolderOnWith.of_dist_le fun x hx y hy => by
    rw [dist_neg_neg, dist_eq_norm, ← WithLp.toLp_sub]
    refine (rs_norm_vec_le _).trans ?_
    rw [← dist_eq_norm]
    have := hf.dist_le hx hy
    push_cast
    linarith

end PLaplaceGenus

#print axioms PLaplaceGenus.rs_uniformlyEllipticOn
#print axioms PLaplaceGenus.rs_holder_matrixBilinearForm
#print axioms PLaplaceGenus.rs_holder_neg_vec
