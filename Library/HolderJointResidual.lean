import HolderJointPower
import HolderResidualPolynomials

noncomputable section
open TauCeti Filter
open scoped NNReal Topology BigOperators

namespace PLaplaceGenus

variable {X : Type*} [MetricSpace X] [Nonempty X] {α : ℝ≥0}
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "H" => HolderSpace α X ℝ

omit [Nonempty X] in
/-- The squared length is analytic in both its metric and first jet readings. -/
theorem jetQ_joint_analytic
    (C : W → Fin 2 → Fin 2 → H) (v : Fin 2 → W →L[ℝ] H) (w₀ : W)
    (hC : ∀ i j, AnalyticAt ℝ (fun w => C w i j) w₀) :
    AnalyticAt ℝ (fun w => jetQ (C w) v w) w₀ := by
  unfold jetQ
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  exact ((hC i j).mul ((v i).analyticAt w₀)).mul ((v j).analyticAt w₀)

/-- The jet residual is jointly analytic in the exponent, jets, and any
analytically parameterized Hölder coefficient fields. -/
theorem exists_jet_residual_joint_analytic
    (C B dB : W → Fin 2 → Fin 2 → H)
    (dC : W → Fin 2 → Fin 2 → Fin 2 → H)
    (v : Fin 2 → W →L[ℝ] H) (h : Fin 2 → Fin 2 → W →L[ℝ] H)
    (r : W → ℝ) (w₀ : W)
    (hC : ∀ i j, AnalyticAt ℝ (fun w => C w i j) w₀)
    (hB : ∀ i j, AnalyticAt ℝ (fun w => B w i j) w₀)
    (hdB : ∀ i j, AnalyticAt ℝ (fun w => dB w i j) w₀)
    (hdC : ∀ k i j, AnalyticAt ℝ (fun w => dC w k i j) w₀)
    (hr : AnalyticAt ℝ r w₀) {m : ℝ} (hm : 0 < m)
    (hq : ∀ x, m ≤ jetQ (C w₀) v w₀ x) :
    ∃ F : W → H, AnalyticAt ℝ F w₀ ∧ ∀ᶠ w in 𝓝 w₀, ∀ x,
      F w x = (jetQ (C w) v w x) ^ (r w) * jetP (B w) (dB w) v h w x +
        r w * (jetQ (C w) v w x) ^ (r w - 1) * jetR (C w) (B w) (dC w) v h w x := by
  let Q (w : W) := jetQ (C w) v w
  let P (w : W) := jetP (B w) (dB w) v h w
  let R (w : W) := jetR (C w) (B w) (dC w) v h w
  have hQa : AnalyticAt ℝ Q w₀ := jetQ_joint_analytic C v w₀ hC
  have hPa : AnalyticAt ℝ P w₀ := by
    unfold P jetP
    apply Finset.analyticAt_fun_sum
    intro i _
    apply Finset.analyticAt_fun_sum
    intro j _
    exact ((hB i j).mul ((h i j).analyticAt w₀)).add ((hdB i j).mul ((v j).analyticAt w₀))
  have hRa : AnalyticAt ℝ R w₀ := by
    unfold R jetR
    apply Finset.analyticAt_fun_sum
    intro k _
    apply AnalyticAt.mul
    · apply Finset.analyticAt_fun_sum
      intro i _
      apply Finset.analyticAt_fun_sum
      intro j _
      exact (((hdC k i j).mul ((v i).analyticAt w₀)).mul ((v j).analyticAt w₀)).add
        ((hC i j).mul ((((h k i).analyticAt w₀).mul ((v j).analyticAt w₀)).add
          (((v i).analyticAt w₀).mul ((h k j).analyticAt w₀))))
    · apply Finset.analyticAt_fun_sum
      intro j _
      exact (hB k j).mul ((v j).analyticAt w₀)
  obtain ⟨A, hAa, hAe⟩ := exists_holder_rpow_joint_analytic (r w₀) (Q w₀) hm hq
  obtain ⟨D, hDa, hDe⟩ := exists_holder_rpow_joint_analytic (r w₀ - 1) (Q w₀) hm hq
  have ha := hr.prod hQa
  have hd : AnalyticAt ℝ (fun w => (r w - 1, Q w)) w₀ :=
    (hr.sub (analyticAt_const (v := (1 : ℝ)))).prod hQa
  let F (w : W) := A (r w, Q w) * P w + r w • (D (r w - 1, Q w) * R w)
  have hAcomp : AnalyticAt ℝ (fun w => A (r w, Q w)) w₀ := hAa.comp_of_eq ha rfl
  have hDcomp : AnalyticAt ℝ (fun w => D (r w - 1, Q w)) w₀ := hDa.comp_of_eq hd rfl
  refine ⟨F, (hAcomp.mul hPa).add (hr.smul (hDcomp.mul hRa)), ?_⟩
  filter_upwards [ha.continuousAt.eventually hAe, hd.continuousAt.eventually hDe] with w hw₁ hw₂ x
  simp only [F, HolderSpace.add_apply, HolderSpace.mul_apply, HolderSpace.smul_apply,
    smul_eq_mul, hw₁ x, hw₂ x, Q, P, R]
  ring

#print axioms exists_jet_residual_joint_analytic

end PLaplaceGenus
