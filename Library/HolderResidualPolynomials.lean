import HolderCenteredPower
noncomputable section
open TauCeti Filter
open scoped NNReal Topology BigOperators
namespace PLaplaceGenus
variable {X : Type*} [MetricSpace X] [Nonempty X] {α : ℝ≥0}
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "H" => HolderSpace α X ℝ

def jetQ (C : Fin 2 → Fin 2 → H) (v : Fin 2 → W →L[ℝ] H) (w : W) : H :=
  ∑ i, ∑ j, C i j * v i w * v j w

def jetP (B dB : Fin 2 → Fin 2 → H) (v : Fin 2 → W →L[ℝ] H)
    (h : Fin 2 → Fin 2 → W →L[ℝ] H) (w : W) : H :=
  ∑ i, ∑ j, (B i j * h i j w + dB i j * v j w)

def jetR (C B : Fin 2 → Fin 2 → H) (dC : Fin 2 → Fin 2 → Fin 2 → H)
    (v : Fin 2 → W →L[ℝ] H) (h : Fin 2 → Fin 2 → W →L[ℝ] H) (w : W) : H :=
  ∑ k, (∑ i, ∑ j, (dC k i j * v i w * v j w +
    C i j * (h k i w * v j w + v i w * h k j w))) * (∑ j, B k j * v j w)

omit [Nonempty X] in
theorem jetQ_analytic (C : Fin 2 → Fin 2 → H) (v : Fin 2 → W →L[ℝ] H) (w : W) :
    AnalyticAt ℝ (jetQ C v) w := by
  unfold jetQ
  apply Finset.analyticAt_fun_sum
  intro i hi
  apply Finset.analyticAt_fun_sum
  intro j hj
  exact (analyticAt_const.mul ((v i).analyticAt w)).mul ((v j).analyticAt w)

omit [Nonempty X] in
theorem jetP_analytic (B dB : Fin 2 → Fin 2 → H) (v : Fin 2 → W →L[ℝ] H)
    (h : Fin 2 → Fin 2 → W →L[ℝ] H) (w : W) : AnalyticAt ℝ (jetP B dB v h) w := by
  unfold jetP
  apply Finset.analyticAt_fun_sum
  intro i hi
  apply Finset.analyticAt_fun_sum
  intro j hj
  exact (analyticAt_const.mul ((h i j).analyticAt w)).add (analyticAt_const.mul ((v j).analyticAt w))

omit [Nonempty X] in
theorem jetR_analytic (C B : Fin 2 → Fin 2 → H) (dC : Fin 2 → Fin 2 → Fin 2 → H)
    (v : Fin 2 → W →L[ℝ] H) (h : Fin 2 → Fin 2 → W →L[ℝ] H) (w : W) :
    AnalyticAt ℝ (jetR C B dC v h) w := by
  unfold jetR
  apply Finset.analyticAt_fun_sum
  intro k hk
  apply AnalyticAt.mul
  · apply Finset.analyticAt_fun_sum
    intro i hi
    apply Finset.analyticAt_fun_sum
    intro j hj
    exact ((analyticAt_const.mul ((v i).analyticAt w)).mul ((v j).analyticAt w)).add
      (analyticAt_const.mul ((((h k i).analyticAt w).mul ((v j).analyticAt w)).add
        (((v i).analyticAt w).mul ((h k j).analyticAt w))))
  · apply Finset.analyticAt_fun_sum
    intro j hj
    exact analyticAt_const.mul ((v j).analyticAt w)

theorem exists_jet_residual_analytic (C B dB : Fin 2 → Fin 2 → H)
    (dC : Fin 2 → Fin 2 → Fin 2 → H) (v : Fin 2 → W →L[ℝ] H)
    (h : Fin 2 → Fin 2 → W →L[ℝ] H) (w₀ : W) (r : ℝ) {m : ℝ}
    (hm : 0 < m) (hq : ∀ x, m ≤ jetQ C v w₀ x) :
    ∃ F : W → H, AnalyticAt ℝ F w₀ ∧ ∀ᶠ w in 𝓝 w₀, ∀ x,
      F w x = (jetQ C v w x) ^ r * jetP B dB v h w x +
        r * (jetQ C v w x) ^ (r - 1) * jetR C B dC v h w x := by
  obtain ⟨a, ha, hea⟩ := exists_holder_rpow_analytic (jetQ C v w₀) hm hq r
  obtain ⟨b, hb, heb⟩ := exists_holder_rpow_analytic (jetQ C v w₀) hm hq (r - 1)
  let F : W → H := fun w => a (jetQ C v w) * jetP B dB v h w +
    r • (b (jetQ C v w) * jetR C B dC v h w)
  have hq' := jetQ_analytic C v w₀
  refine ⟨F, ?_, ?_⟩
  · exact ((ha.comp hq').mul (jetP_analytic B dB v h w₀)).add
      (by
        have ht := ((hb.comp hq').mul (jetR_analytic C B dC v h w₀)).const_smul (c := r)
        convert ht using 1
        funext w
        rfl)
  · filter_upwards [hq'.continuousAt.eventually hea, hq'.continuousAt.eventually heb] with w hw₁ hw₂ x
    simp only [F, HolderSpace.add_apply, HolderSpace.mul_apply, HolderSpace.smul_apply,
      smul_eq_mul, hw₁ x, hw₂ x]
    ring
#print axioms exists_jet_residual_analytic
end PLaplaceGenus
