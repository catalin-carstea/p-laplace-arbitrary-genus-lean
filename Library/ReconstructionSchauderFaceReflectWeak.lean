import ReconstructionSchauderFaceReflectData

/-!
# Reconstruction, G1 face premise: the reflected weak equation

For a symmetric constant matrix with `A₁₀ = m A₀₀` and the trace condition `f₁ = m f₀` on the
face, the odd reflection solves `div (A ∇ṽ + F̃) = 0` weakly on the full ball `B(q₀, ρ)`:
`rsExt_weak`. The lower half of the integral is transported by `S` (measure preserving), which
turns the equation into the original one tested with `χ - χ ∘ S`; that test function vanishes on
the face, so `rs_weak_of_face_vanishing` applies.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

open TauCeti

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem rs_continuousOn_of_dist_le {β : ℝ≥0} (hβ : 0 < β) {s : Set ChartPlane}
    {u : ChartPlane → Covector} {K : ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (u x) (u y) ≤ K * dist x y ^ (β : ℝ)) : ContinuousOn u s := by
  have hH : HolderOnWith K.toNNReal β u s := HolderOnWith.of_dist_le fun x hx y hy =>
    (h x hx y hy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K)
      (Real.rpow_nonneg dist_nonneg _))
  exact hH.continuousOn hβ

theorem rs_volume_face : volume {y : ChartPlane | y 0 = 0} = 0 := by
  have h : {y : ChartPlane | y 0 = 0} = (LinearMap.ker
      ((EuclideanSpace.proj (0 : Fin 2) : ChartPlane →L[ℝ] ℝ) : ChartPlane →ₗ[ℝ] ℝ) :
        Set ChartPlane) := by
    ext y; simp
  rw [h]
  refine Measure.addHaar_submodule volume _ fun htop => ?_
  have h1 : (e 0 : ChartPlane) ∈ LinearMap.ker
      ((EuclideanSpace.proj (0 : Fin 2) : ChartPlane →L[ℝ] ℝ) : ChartPlane →ₗ[ℝ] ℝ) :=
    htop ▸ Submodule.mem_top
  simp at h1

theorem rs_neg_rsSv_add (m : ℝ) (a b : Covector) : -rsSv m a + -rsSv m b = -rsSv m (a + b) := by
  funext i
  fin_cases i <;> simp [rsSv]
  ring

theorem rs_integral_split_refl (m : ℝ) {Φ : ChartPlane → ℝ} (hΦ : Integrable Φ) :
    ∫ x, Φ x = ∫ y in {y : ChartPlane | 0 < y 0}, (Φ y + Φ (rsRefl m y)) := by
  have hPm : MeasurableSet {y : ChartPlane | 0 < y 0} :=
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ 0).measurable
  have hmp := rsRefl_measurePreserving m
  have hme := rsRefl_measurableEmbedding m
  have hpre : rsRefl m ⁻¹' {y : ChartPlane | 0 < y 0}ᶜ = {y | 0 ≤ y 0} := by
    ext y; simp [rsRefl_apply_zero]
  have hae : ({y | 0 ≤ y 0} : Set ChartPlane) =ᵐ[volume] {y : ChartPlane | 0 < y 0} := by
    refine ae_eq_set.2 ⟨measure_mono_null (fun y hy => ?_) rs_volume_face, ?_⟩
    · exact le_antisymm (not_lt.1 hy.2) hy.1
    · have : {y : ChartPlane | 0 < y 0} \ {y : ChartPlane | 0 ≤ y 0} = ∅ := by
        ext y
        simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false]
        exact fun h => h.2 (le_of_lt (show 0 < y 0 from h.1))
      rw [this, measure_empty]
  have h2 : ∫ x in {y : ChartPlane | 0 < y 0}ᶜ, Φ x =
      ∫ y in {y : ChartPlane | 0 < y 0}, Φ (rsRefl m y) := by
    rw [← hmp.setIntegral_preimage_emb hme Φ _, hpre]
    exact setIntegral_congr_set hae
  have hΦS : Integrable (fun y => Φ (rsRefl m y)) := (hmp.integrable_comp_emb hme).2 hΦ
  rw [← integral_add_compl hPm hΦ, h2, ← integral_add hΦ.integrableOn hΦS.integrableOn]

variable {β : ℝ≥0} {lam Lam : ℝ} {q₀ : ChartPlane} {A : Covector →L[ℝ] Covector}
  {f g : ChartPlane → Covector} {w : ChartPlane → ℝ} {M Kg : ℝ≥0} {m ρ : ℝ}

/-- **The reflected weak equation** on the full ball. -/
theorem rsExt_weak (hβ : 0 < β) (hβ1 : β < 1) (hq₀ : q₀ 0 = 0)
    (hs : rsEnt A 0 1 = rsEnt A 1 0) (hm : m * rsEnt A 0 0 = rsEnt A 1 0)
    (htr : ∀ q ∈ rrClosedPatch q₀ 1, q 0 = 0 → f q 1 = m * f q 0)
    (d : RSZeroData β lam Lam 1 q₀ (fun _ => A) f g w M Kg) (hρ : 0 < ρ)
    (hμ : (2 + 4 * |m|) * ρ ≤ 1) {χ : ChartPlane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ ball q₀ ρ) :
    ∫ x, fderiv ℝ χ x (WithLp.toLp 2 (A (rsExtG m g x) + rsExtF m f x)) = 0 := by
  have hGc := rs_continuousOn_of_dist_le hβ (rsExtG_holder hβ hβ1 hq₀ d hρ hμ)
  have hFc := rs_continuousOn_of_dist_le hβ (rsExtF_holder hβ1 hq₀ d hρ hμ htr)
  have hVc : ContinuousOn (fun x => WithLp.toLp 2 (A (rsExtG m g x) + rsExtF m f x) :
      ChartPlane → ChartPlane) (closedBall q₀ ρ) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn ((A.continuous.comp_continuousOn hGc).add hFc)
  have hχc : HasCompactSupport χ := (isCompact_closedBall q₀ ρ).of_isClosed_subset
    (isClosed_tsupport χ) (hχs.trans ball_subset_closedBall)
  have hdχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have hΦ : Integrable fun x => fderiv ℝ χ x (WithLp.toLp 2 (A (rsExtG m g x) + rsExtF m f x)) :=
    rb_integrable_of_tsupport hχc
      ((hdχ.continuousOn.clm_apply hVc).mono (hχs.trans ball_subset_closedBall))
      fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx]
  rw [rs_integral_split_refl m hΦ]
  have hχd : ∀ z, HasFDerivAt χ (fderiv ℝ χ z) z := fun z =>
    (hχ.differentiable (by simp) z).hasFDerivAt
  have hpt : ∀ y ∈ {y : ChartPlane | 0 < y 0},
      fderiv ℝ χ y (WithLp.toLp 2 (A (rsExtG m g y) + rsExtF m f y)) +
        fderiv ℝ χ (rsRefl m y) (WithLp.toLp 2 (A (rsExtG m g (rsRefl m y)) +
          rsExtF m f (rsRefl m y))) =
      fderiv ℝ (fun z => χ z - χ (rsRefl m z)) y (WithLp.toLp 2 (A (g y) + f y)) := by
    intro y hy
    have hy0 : 0 < y 0 := hy
    have hSy0 : ¬ 0 ≤ rsRefl m y 0 := by simp [rsRefl_apply_zero, hy0]
    have hφd : HasFDerivAt (fun z => χ z - χ (rsRefl m z))
        (fderiv ℝ χ y - (fderiv ℝ χ (rsRefl m y)).comp (rsRefl m)) y :=
      (hχd y).sub ((hχd (rsRefl m y)).comp y (rsRefl m).hasFDerivAt)
    have hG1 : rsExtG m g y = g y := by simp [rsExtG, hy0.le]
    have hF1 : rsExtF m f y = f y := by simp [rsExtF, hy0.le]
    have hV2 : WithLp.toLp 2 (A (rsExtG m g (rsRefl m y)) + rsExtF m f (rsRefl m y)) =
        -(rsRefl m (WithLp.toLp 2 (A (g y) + f y))) := by
      simp only [rsExtG, rsExtF, hSy0, ↓reduceIte, rsRefl_invol, map_neg,
        rs_clm_rsSt hs hm, rs_neg_rsSv_add, WithLp.toLp_neg, rsRefl_toLp]
    rw [hG1, hF1, hV2, hφd.fderiv, map_neg, sub_apply,
      ContinuousLinearMap.comp_apply]
    ring
  have hPm : MeasurableSet {y : ChartPlane | 0 < y 0} :=
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ 0).measurable
  rw [setIntegral_congr_fun hPm hpt]
  have hφ : ContDiff ℝ ∞ (fun z => χ z - χ (rsRefl m z)) := hχ.sub (hχ.comp (rsRefl m).contDiff)
  have hφs : tsupport (fun z => χ z - χ (rsRefl m z)) ⊆ ball q₀ 1 := by
    have hKc : IsClosed (tsupport χ ∪ rsRefl m '' tsupport χ) :=
      (hχc.isCompact.union (hχc.isCompact.image (rsRefl m).continuous)).isClosed
    have hsK : tsupport (fun z => χ z - χ (rsRefl m z)) ⊆ tsupport χ ∪ rsRefl m '' tsupport χ :=
      closure_minimal (fun y hy => by
        by_contra hyK
        have h1 : y ∉ tsupport χ := fun h => hyK (Or.inl h)
        have h2 : rsRefl m y ∉ tsupport χ := fun h => hyK (Or.inr ⟨rsRefl m y, h, rsRefl_invol m y⟩)
        exact hy (by simp [image_eq_zero_of_notMem_tsupport h1,
          image_eq_zero_of_notMem_tsupport h2])) hKc
    refine hsK.trans (union_subset ?_ ?_)
    · exact hχs.trans (ball_subset_ball (rs_rho_lt_one hρ hμ).le)
    · rintro _ ⟨z, hz, rfl⟩
      have hz' := mem_ball.1 (hχs hz)
      rw [mem_ball]
      refine (rs_dist_rsRefl_center hq₀ z).trans_lt ?_
      have : (2 + 4 * |m|) * dist z q₀ < (2 + 4 * |m|) * ρ :=
        mul_lt_mul_of_pos_left hz' (by positivity)
      linarith
  have hφ0 : ∀ x : ChartPlane, x 0 = 0 → (fun z => χ z - χ (rsRefl m z)) x = 0 := fun x hx => by
    simp [rsRefl_face hx]
  have hU : ContinuousOn (fun x => WithLp.toLp 2 (A (g x) + f x) : ChartPlane → ChartPlane)
      (rrClosedPatch q₀ 1) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn
      ((A.continuous.comp_continuousOn (d.ghol.continuousOn hβ)).add (d.fhol.continuousOn hβ))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := rrPatch q₀ 1) hPm
    (fun x (hx : x ∈ rrPatch q₀ 1) => hx.2) fun x hx => ?_]
  · exact rs_weak_of_face_vanishing hU (fun ψ hψ hψs => d.weak ψ hψ hψs) hφ hφs hφ0
  · have hx1 : x ∉ tsupport (fun z => χ z - χ (rsRefl m z)) := fun h => hx.2 ⟨hφs h, hx.1⟩
    simp [fderiv_of_notMem_tsupport ℝ hx1]

end PLaplaceGenus

#print axioms PLaplaceGenus.rsExt_weak
