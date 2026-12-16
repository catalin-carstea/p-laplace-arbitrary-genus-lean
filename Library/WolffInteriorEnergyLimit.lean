import WolffMixedCaccioppoli
import SobolevGradientBoundedLimit
import TauCeti.Analysis.Sobolev.W1p.Restriction

noncomputable section

open MeasureTheory TopologicalSpace TauCeti TauCeti.PDE Filter Set Metric
open scoped InnerProductSpace Topology

namespace PLaplaceGenus.Wolff

variable {ι I : Type*} [Fintype ι] [DecidableEq ι]
  {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]

/-- A uniform mixed-data energy bound on an outer ball supplies a
canonical Sobolev witness on the inner ball for the strong L² limit. -/
theorem exists_W1p_of_tendsto_mixed_ball_uniform
    {Ω U : Opens (EuclideanSpace ℝ ι)} {x₀ : EuclideanSpace ℝ ι} {r R : ℝ}
    (hΩ : (Ω : Set _) = ball x₀ R) (hU : (U : Set _) = ball x₀ r) (hrR : r < R)
    {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      (_ha : AEStronglyMeasurable a (μ.restrict Ω))
      (_hell : UniformlyEllipticOn (Ω : Set _) a lam Lam)
      {l : Filter I} [l.NeBot] (u : I → W1p μ Ω 2)
      (v : Lp ℝ 2 (μ.restrict U)) {N : ℝ} (hN : 0 ≤ N)
      (f : I → Lp ℝ 2 (μ.restrict Ω))
      (G : I → Lp (EuclideanSpace ℝ ι) 2 (μ.restrict Ω)),
      Tendsto (fun i => W1p.value (W1p.restrictL (show U ≤ Ω from by
        change (U : Set (EuclideanSpace ℝ ι)) ⊆ (Ω : Set (EuclideanSpace ℝ ι))
        rw [hU, hΩ]
        exact ball_subset_ball hrR.le) (u i))) l (𝓝 v) →
      (∀ᶠ i in l, ‖W1p.value (u i)‖ ≤ N ∧ ‖f i‖ ≤ N ∧ ‖G i‖ ≤ N ∧
        ∀ z : W1p0 μ Ω 2, energyFormH1 a 0 0 (u i) z.val =
          (∫ x in Ω, f i x * W1p.value z.val x ∂μ) -
            ∫ x in Ω, ⟪G i x, W1p.gradient z.val x⟫_ℝ ∂μ) →
      ∃ w : W1p μ U 2, W1p.value w = v ∧ ‖W1p.gradient w‖ ≤ C * N := by
  obtain ⟨K, hK, hCacc⟩ :=
    exists_setIntegral_ball_gradient_sq_le_mixed_uniform (ι := ι)
  let A := 2 * ((2 * Lam / lam) ^ 2 + 1) * (K / (R - r)) ^ 2
  let B := A + 4 / lam + 12 / lam ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, ?_⟩
  intro a ha hell l _ u v N hN f G hv heq
  have hSub : U ≤ Ω := by
    change (U : Set (EuclideanSpace ℝ ι)) ⊆ (Ω : Set (EuclideanSpace ℝ ι))
    rw [hU, hΩ]
    exact ball_subset_ball hrR.le
  -- The constant from the cutoff theorem is independent of both data.
  have hBounds : ∀ᶠ i in l, ‖W1p.gradient (W1p.restrictL hSub (u i))‖ ≤ Real.sqrt B * N := by
    filter_upwards [heq] with i hi
    obtain ⟨huN, hfN, hGN, hweak⟩ := hi
    have hball : ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ ι)) := by rw [hΩ]
    have hEst := hCacc (u := u i) hell ha (Lp.memLp (f i)) (Lp.memLp (G i)) hweak hrR hball
    rw [← hΩ, ← hU] at hEst
    have hg : (∫ x in U, ‖W1p.gradient (u i) x‖ ^ 2 ∂μ) =
        ‖W1p.gradient (W1p.restrictL hSub (u i))‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      exact integral_congr_ae ((W1p.gradient_restrictL_ae hSub (u i)).symm.mono
        fun x hx => congrArg (fun v : EuclideanSpace ℝ ι => ‖v‖ ^ 2) hx)
    have hV := W1p.integral_value_sq_eq_norm_value_sq (u i)
    have hF : (∫ x in Ω, f i x ^ 2 ∂μ) = ‖f i‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp [Real.norm_eq_abs, sq_abs])
    have hG := Lp.integral_norm_sq_eq_norm_sq (G i)
    have hfu : Integrable (fun x => f i x ^ 2 + W1p.value (u i) x ^ 2) (μ.restrict Ω) :=
      (Lp.memLp (f i)).integrable_sq.add (Lp.memLp (W1p.value (u i))).integrable_sq
    have hGi := (Lp.memLp (G i)).norm.integrable_sq
    rw [hg, hV, integral_add (hfu.const_mul (2 / lam)) (hGi.const_mul (12 / lam ^ 2)),
      integral_const_mul, integral_const_mul, integral_add
        (Lp.memLp (f i)).integrable_sq (Lp.memLp (W1p.value (u i))).integrable_sq,
      hF, hV, hG] at hEst
    have hBnd : ‖W1p.gradient (W1p.restrictL hSub (u i))‖ ^ 2 ≤ B * N ^ 2 := by
      calc
        _ ≤ A * ‖W1p.value (u i)‖ ^ 2 +
            2 / lam * (‖f i‖ ^ 2 + ‖W1p.value (u i)‖ ^ 2) + 12 / lam ^ 2 * ‖G i‖ ^ 2 := by
          simpa only [A, add_assoc] using hEst
        _ ≤ A * N ^ 2 + 2 / lam * (N ^ 2 + N ^ 2) + 12 / lam ^ 2 * N ^ 2 := by gcongr
        _ = _ := by dsimp only [B]; ring
    have hRight : 0 ≤ Real.sqrt B * N := by positivity
    exact le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt hB]) hRight
  exact exists_W1p_of_tendsto_value_of_gradient_bound (fun i => W1p.restrictL hSub (u i)) v hv hBounds

theorem exists_W1p_of_tendsto_mixed_ball
    {Ω U : Opens (EuclideanSpace ℝ ι)} {x₀ : EuclideanSpace ℝ ι} {r R : ℝ}
    (hΩ : (Ω : Set _) = ball x₀ R) (hU : (U : Set _) = ball x₀ r) (hrR : r < R)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : AEStronglyMeasurable a (μ.restrict Ω))
    (hell : UniformlyEllipticOn (Ω : Set _) a lam Lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : Filter I} [l.NeBot] (u : I → W1p μ Ω 2)
      (v : Lp ℝ 2 (μ.restrict U)) {N : ℝ} (hN : 0 ≤ N)
      (f : I → Lp ℝ 2 (μ.restrict Ω))
      (G : I → Lp (EuclideanSpace ℝ ι) 2 (μ.restrict Ω)),
      Tendsto (fun i => W1p.value (W1p.restrictL (show U ≤ Ω from by
        change (U : Set (EuclideanSpace ℝ ι)) ⊆ (Ω : Set (EuclideanSpace ℝ ι))
        rw [hU, hΩ]
        exact ball_subset_ball hrR.le) (u i))) l (𝓝 v) →
      (∀ᶠ i in l, ‖W1p.value (u i)‖ ≤ N ∧ ‖f i‖ ≤ N ∧ ‖G i‖ ≤ N ∧
        ∀ z : W1p0 μ Ω 2, energyFormH1 a 0 0 (u i) z.val =
          (∫ x in Ω, f i x * W1p.value z.val x ∂μ) -
            ∫ x in Ω, ⟪G i x, W1p.gradient z.val x⟫_ℝ ∂μ) →
      ∃ w : W1p μ U 2, W1p.value w = v ∧ ‖W1p.gradient w‖ ≤ C * N := by
  obtain ⟨C, hC, hEst⟩ := exists_W1p_of_tendsto_mixed_ball_uniform
    (I := I) (μ := μ) hΩ hU hrR (Lam := Lam) hell.pos
  exact ⟨C, hC, hEst ha hell⟩

#print axioms exists_W1p_of_tendsto_mixed_ball_uniform
#print axioms exists_W1p_of_tendsto_mixed_ball

end PLaplaceGenus.Wolff
