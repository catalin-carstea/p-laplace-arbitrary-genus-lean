import WeakDerivativeQuadraticChain
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

namespace PLaplaceGenus

set_option maxHeartbeats 10000000 in
/-- A weak chain rule for a bounded parameter field with bounded
derivative and an L² differentiated field. Quadratic growth along
the parameter direction and linear growth along the second
direction both give an integrable differentiated composition. -/
theorem hasWeakFDerivOn_anisotropic_comp
    {E X F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {Ω : Opens E} [IsFiniteMeasure (μ.restrict (Ω : Set E))]
    {l : E → X} {Dl : E → E →L[ℝ] X} (hl : HasWeakFDerivOn μ Ω l Dl)
    (hlm : AEStronglyMeasurable l (μ.restrict (Ω : Set E)))
    (hDlm : AEStronglyMeasurable Dl (μ.restrict (Ω : Set E)))
    {u : E → F} {Du : E → E →L[ℝ] F}
    (hu : HasWeakFDerivOn μ Ω u Du) (hu₂ : MemLp u 2 (μ.restrict (Ω : Set E)))
    (hDu₂ : MemLp Du 2 (μ.restrict (Ω : Set E)))
    {g : X × F → G} (hg : ContDiff ℝ 1 g)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hDB : ∀ x, ‖Dl x‖ ≤ B)
    (hG : ∀ x, ‖g (l x, u x)‖ ≤ C * (1 + ‖u x‖^2))
    (hD : ∀ x v : X × F, (∃ y, x = (l y, u y)) →
      ‖fderiv ℝ g x v‖ ≤ C * ((1 + ‖x.2‖^2) * ‖v.1‖ + (1 + ‖x.2‖) * ‖v.2‖)) :
    HasWeakFDerivOn μ Ω (fun x => g (l x, u x))
      (fun x => (fderiv ℝ g (l x, u x)).comp ((Dl x).prod (Du x))) := by
  let ν := μ.restrict (Ω : Set E)
  let P := X × F
  let w := fun x => (l x, u x)
  let Dw := fun x => (Dl x).prod (Du x)
  have hw : HasWeakFDerivOn μ Ω w Dw := hl.prodMk hu
  have hwm : AEStronglyMeasurable w ν := hlm.prodMk hu₂.aestronglyMeasurable
  have hDwm : AEStronglyMeasurable Dw ν :=
    ((ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E) (F := X) (G := F) ℝ).continuous).comp_aestronglyMeasurable
      (hDlm.prodMk hDu₂.aestronglyMeasurable)
  let S := fun x => 1 + ‖u x‖^2 + ‖Du x‖^2
  have hS₀ (x : E) : 0 ≤ S x := by dsimp only [S]; positivity
  have hSi : Integrable S ν :=
    ((integrable_const (1 : ℝ)).add ((memLp_two_iff_integrable_sq_norm hu₂.aestronglyMeasurable).1 hu₂)).add
      ((memLp_two_iff_integrable_sq_norm hDu₂.aestronglyMeasurable).1 hDu₂)
  let Z := fun x => (fderiv ℝ g (w x)).comp (Dw x)
  have hMix (x : E) : (1 + ‖u x‖) * ‖Du x‖ ≤ S x := by
    dsimp only [S]
    nlinarith [sq_nonneg (1 - ‖Du x‖), sq_nonneg (‖u x‖ - ‖Du x‖)]
  have hL (x : E) : 1 + ‖u x‖^2 ≤ S x := le_add_of_nonneg_right (sq_nonneg _)
  have hWop (x : E) : ‖Dw x‖ ≤ B + ‖Du x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def, max_le_iff]
    exact ⟨((Dl x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      ((hDB x).trans (le_add_of_nonneg_right (norm_nonneg _))) (norm_nonneg _)),
      ((Du x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (norm_nonneg _))⟩
  let C₁ := C * (B + 1)
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hZb (x : E) : ‖Z x‖ ≤ C₁ * S x := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hdv := hD (w x) (Dw x v) ⟨x, rfl⟩
    change ‖Z x v‖ ≤ _
    refine hdv.trans ?_
    change C * ((1 + ‖u x‖^2) * ‖Dl x v‖ + (1 + ‖u x‖) * ‖Du x v‖) ≤ _
    calc
      _ ≤ C * ((1 + ‖u x‖^2) * (B * ‖v‖) + (1 + ‖u x‖) * (‖Du x‖ * ‖v‖)) := by
        gcongr
        · exact ((Dl x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hDB x) (norm_nonneg _))
        · exact (Du x).le_opNorm v
      _ = C * ((B * (1 + ‖u x‖^2) + (1 + ‖u x‖) * ‖Du x‖) * ‖v‖) := by ring
      _ ≤ C * ((B * S x + S x) * ‖v‖) := by
        gcongr
        exacts [hL x, hMix x]
      _ = _ := by dsimp only [C₁]; ring
  let χ : ContDiffBump (0 : P) := ⟨1, 2, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ 1 (χ : P → ℝ) := χ.contDiff
  obtain ⟨A, hA⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hχ.continuous_fderiv one_ne_zero)
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  let R := fun n : ℕ => (n : ℝ) + 1
  have hR (n : ℕ) : 0 < R n := by dsimp only [R]; positivity
  have hR₁ (n : ℕ) : 1 ≤ R n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  let T := fun n => (R n)⁻¹ • ContinuousLinearMap.id ℝ P
  let ψ := fun n x => χ (T n x)
  let gn := fun n x => ψ n x • g x
  have hψ (n : ℕ) : ContDiff ℝ 1 (ψ n) := hχ.comp (T n).contDiff
  have hgn (n : ℕ) : ContDiff ℝ 1 (gn n) := (hψ n).smul hg
  have hψb (n : ℕ) (x : P) : 0 ≤ ψ n x ∧ ψ n x ≤ 1 := ⟨χ.nonneg, χ.le_one⟩
  have hψD (n : ℕ) (x : P) : ‖fderiv ℝ (ψ n) x‖ ≤ (R n)⁻¹ * A := by
    have hd := (((hχ.differentiable one_ne_zero) (T n x)).hasFDerivAt.comp x
      (T n).hasFDerivAt).fderiv
    change fderiv ℝ (ψ n) x = _ at hd
    rw [hd]
    refine ((fderiv ℝ (χ : P → ℝ) (T n x)).opNorm_comp_le _).trans ?_
    rw [mul_comm (R n)⁻¹ A]
    refine mul_le_mul (hA _) ?_ (norm_nonneg _) hA₀
    dsimp only [T]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR n).le)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have hOff (n : ℕ) : tsupport (gn n) ⊆ closedBall (0 : P) (2 * R n) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hout
    have hx₀ : 2 * R n ≤ ‖x‖ := by
      rw [mem_closedBall, dist_zero_right, not_le] at hout
      exact hout.le
    have hnot : T n x ∉ support χ := by
      rw [χ.support_eq, mem_ball, dist_zero_right]
      have h2 : 2 ≤ ‖T n x‖ := by
        simp only [T, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (hR n).le), ← div_eq_inv_mul]
        exact (le_div_iff₀ (hR n)).2 hx₀
      exact not_lt_of_ge h2
    exact hx (by simp only [gn, ψ, notMem_support.mp hnot, zero_smul])
  have hWeak (n : ℕ) : HasWeakFDerivOn μ Ω (gn n ∘ w)
      (fun x => (fderiv ℝ (gn n) (w x)).comp (Dw x)) := by
    have hc : HasCompactSupport (gn n) :=
      (isCompact_closedBall (0 : P) (2 * R n)).of_isClosed_subset isClosed_closure (hOff n)
    obtain ⟨b, hb⟩ := (hc.fderiv ℝ).exists_bound_of_continuous ((hgn n).continuous_fderiv one_ne_zero)
    apply hasWeakFDerivOn_contDiff_comp_of_bounded_fderiv hw (hgn n) (M := b.toNNReal)
    exact fun x => (by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hb x).trans (Real.le_coe_toNNReal _))
  let Zn := fun n x => (fderiv ℝ (gn n) (w x)).comp (Dw x)
  let C₂ := C₁ + 2 * A * C * (2 * B + 1)
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hZnb (n : ℕ) (x : E) : ‖Zn n x‖ ≤ C₂ * S x := by
    by_cases hx : w x ∈ closedBall (0 : P) (2 * R n)
    · have hxU : ‖u x‖ ≤ 2 * R n := (norm_snd_le (w x)).trans (by
        simpa only [mem_closedBall, dist_zero_right] using hx)
      have hψnD := fderiv_fun_smul ((hψ n).differentiable one_ne_zero (w x))
        (hg.differentiable one_ne_zero (w x))
      have hID : Zn n x = ψ n (w x) • Z x +
          ((fderiv ℝ (ψ n) (w x)).comp (Dw x)).smulRight (g (w x)) := by
        dsimp only [Zn, Z, gn]
        rw [hψnD]
        ext v
        simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      rw [hID]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (hψb n (w x)).1, ContinuousLinearMap.norm_smulRight_apply]
      have hscale : (R n)⁻¹ * (1 + ‖u x‖^2) ≤ 2 * (1 + ‖u x‖) := by
        rw [← div_eq_inv_mul, div_le_iff₀ (hR n)]
        nlinarith [mul_le_mul_of_nonneg_right hxU (norm_nonneg (u x)), hR₁ n]
      have hsecond : ‖(fderiv ℝ (ψ n) (w x)).comp (Dw x)‖ * ‖g (w x)‖ ≤
          2 * A * C * (2 * B + 1) * S x := by
        calc
          _ ≤ (((R n)⁻¹ * A) * (B + ‖Du x‖)) * (C * (1 + ‖u x‖^2)) :=
            mul_le_mul (((fderiv ℝ (ψ n) (w x)).opNorm_comp_le (Dw x)).trans
              (mul_le_mul (hψD _ _) (hWop _) (norm_nonneg _) (by positivity))) (hG x)
                (norm_nonneg _) (by positivity)
          _ = (A * C * (B + ‖Du x‖)) * ((R n)⁻¹ * (1 + ‖u x‖^2)) := by ring
          _ ≤ (A * C * (B + ‖Du x‖)) * (2 * (1 + ‖u x‖)) :=
            mul_le_mul_of_nonneg_left hscale (by positivity)
          _ = 2 * A * C * (B * (1 + ‖u x‖) + (1 + ‖u x‖) * ‖Du x‖) := by ring
          _ ≤ 2 * A * C * (B * (2 * S x) + S x) := by
            gcongr
            · dsimp only [S]
              nlinarith [sq_nonneg (‖u x‖ - 1), sq_nonneg ‖Du x‖]
            · exact hMix x
          _ = _ := by ring
      have hfirst := (mul_le_of_le_one_left (norm_nonneg (Z x)) (hψb n (w x)).2).trans (hZb x)
      exact (add_le_add hfirst hsecond).trans_eq (by dsimp only [C₂]; ring)
    · dsimp only [Zn]
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hOff n h)), ContinuousLinearMap.zero_comp, norm_zero]
      positivity
  have hLim (x : P) : ∀ᶠ n : ℕ in atTop, gn n x = g x ∧ fderiv ℝ (gn n) x = fderiv ℝ g x := by
    have ht : Tendsto R atTop atTop := tendsto_atTop_mono
      (show (fun n : ℕ => (n : ℝ)) ≤ R from fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_gt_atTop ‖x‖] with n hn
    have hball : x ∈ ball (0 : P) (R n) := by rwa [mem_ball, dist_zero_right]
    have hnear : gn n =ᶠ[𝓝 x] g := by
      filter_upwards [isOpen_ball.mem_nhds hball] with y hy
      have hy' : ‖y‖ < R n := by simpa only [mem_ball, dist_zero_right] using hy
      have hnrm : ‖T n y‖ ≤ 1 := by
        simp only [T, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (hR n).le), ← div_eq_inv_mul]
        exact (div_le_one₀ (hR n)).2 hy'.le
      have hχy : χ (T n y) = 1 := χ.one_of_mem_closedBall
        (by simpa only [mem_closedBall, dist_zero_right] using hnrm)
      simp only [gn, ψ, hχy, one_smul]
    exact ⟨hnear.eq_of_nhds, hnear.fderiv_eq⟩
  have hGn (n : ℕ) (x : E) : ‖gn n (w x)‖ ≤ C * S x := by
    rw [show gn n (w x) = ψ n (w x) • g (w x) from rfl, norm_smul,
      Real.norm_of_nonneg (hψb n (w x)).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψb n (w x)).2).trans
      ((hG x).trans (mul_le_mul_of_nonneg_left (hL x) hC))
  have hGb (x : E) : ‖g (w x)‖ ≤ C * S x := (hG x).trans (mul_le_mul_of_nonneg_left (hL x) hC)
  have hGa : AEStronglyMeasurable (g ∘ w) ν := hg.continuous.comp_aestronglyMeasurable hwm
  have hGna (n : ℕ) : AEStronglyMeasurable (gn n ∘ w) ν :=
    (hgn n).continuous.comp_aestronglyMeasurable hwm
  have hZa : AEStronglyMeasurable Z ν :=
    (ContinuousLinearMap.compL ℝ E P G).continuous₂.comp_aestronglyMeasurable₂
      ((hg.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable hwm) hDwm
  have hZna (n : ℕ) : AEStronglyMeasurable (Zn n) ν :=
    (ContinuousLinearMap.compL ℝ E P G).continuous₂.comp_aestronglyMeasurable₂
      (((hgn n).continuous_fderiv one_ne_zero).comp_aestronglyMeasurable hwm) hDwm
  have hGi : Integrable (g ∘ w) ν := (hSi.const_mul C).mono' hGa (Eventually.of_forall hGb)
  have hZi : Integrable Z ν := (hSi.const_mul C₁).mono' hZa (Eventually.of_forall hZb)
  have htG := tendsto_lintegral_eNorm_sub_of_eventually_eq hSi hS₀ (fun n => gn n ∘ w) (g ∘ w)
    (C + C) (add_nonneg hC hC) hGna hGa
    (fun n x => (norm_sub_le _ _).trans (by rw [add_mul]; exact add_le_add (hGn n x) (hGb x)))
    (fun x => (hLim (w x)).mono fun _ hx => hx.1)
  have htZ := tendsto_lintegral_eNorm_sub_of_eventually_eq hSi hS₀ Zn Z
    (C₂ + C₁) (add_nonneg hC₂ hC₁) hZna hZa
    (fun n x => (norm_sub_le _ _).trans (by rw [add_mul]; exact add_le_add (hZnb n x) (hZb x)))
    (fun x => (hLim (w x)).mono fun _ hx => congrArg (fun D => D.comp (Dw x)) hx.2)
  exact hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop) (Ω := Ω)
    (IntegrableOn.locallyIntegrableOn hGi)
    (fun v => IntegrableOn.locallyIntegrableOn ((ContinuousLinearMap.apply ℝ G v).integrable_comp hZi))
    hWeak htG htZ

end PLaplaceGenus

#print axioms PLaplaceGenus.hasWeakFDerivOn_anisotropic_comp
