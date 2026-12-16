import ReconstructionSchauderG2Core2

/-!
# Reconstruction, premise G2: the limit of the difference quotients

`rb_tangential_core` (ours, a standard argument): under the hypotheses of
`rb_dq_uniform_hessian`, the mixed second derivatives `∂₁∂ᵢU` are `C^{1,γ}` on the half ball
`K = B̄(x₀, √λ r) ∩ {0 ≤ x₀}`: the gradients `∇(∂ᵢV_h)` of the difference quotients are uniformly
bounded and Hölder (`rb_dq_uniform_hessian`), and `∂ᵢV_h → ∂₁∂ᵢU` pointwise
(`rb_dq_tendsto`), so `rb_gradient_limit` applies.
-/

noncomputable section

open Set Filter Metric Matrix
open scoped NNReal Topology

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The `i`-th column of a bilinear jet, as a covector. -/
def rbJetColumn (i : Fin 2) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] Covector :=
  ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.apply ℝ ℝ (e i)).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (e j))

theorem rbJetColumn_apply (i : Fin 2) (M : E →L[ℝ] E →L[ℝ] ℝ) (j : Fin 2) :
    rbJetColumn i M j = M (e j) (e i) := rfl

theorem rbJetColumn_norm_le (i : Fin 2) (M : E →L[ℝ] E →L[ℝ] ℝ) : ‖rbJetColumn i M‖ ≤ ‖M‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg M)).2 fun j => ?_
  rw [rbJetColumn_apply, Real.norm_eq_abs]
  have := rb_jet_component_le M j i
  simpa [EuclideanSpace.basisFun_apply] using this

theorem rbJetColumn_dist_le (i : Fin 2) (M N : E →L[ℝ] E →L[ℝ] ℝ) :
    dist (rbJetColumn i M) (rbJetColumn i N) ≤ dist M N := by
  rw [dist_eq_norm (rbJetColumn i M) (rbJetColumn i N), ← map_sub,
    @dist_eq_norm _ ContinuousLinearMap.toSeminormedAddCommGroup]
  exact rbJetColumn_norm_le i _

theorem rbLin_rbJetColumn (i : Fin 2) (M : E →L[ℝ] E →L[ℝ] ℝ) :
    rbLin (rbJetColumn i M) = (ContinuousLinearMap.apply ℝ ℝ (e i)).comp M := by
  ext1 y
  have h := rb_fderiv_apply_eq_sum ((ContinuousLinearMap.apply ℝ ℝ (e i)).comp M) y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h
  rw [rbLin_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, h,
    rbJetColumn_apply, rbJetColumn_apply]
  ring

/-- **The limit of the tangential difference quotients.** -/
theorem rb_tangential_hessian_limit {γ : ℝ≥0} (hγ : 0 < γ) {x₀ : E} (hx₀ : 0 ≤ x₀ 0) {s : ℝ}
    (hs : 0 < s) {Q : Set E} {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hshift : ∀ x ∈ rrClosedPatch x₀ s, ∀ t ∈ Icc 0 h₀, x + t • e 1 ∈ Q)
    {dU : E → E →L[ℝ] ℝ} {D2U : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hdU : ∀ x ∈ Q, HasFDerivWithinAt dU (D2U x) Q x)
    (hD2c : ContinuousOn D2U (rrClosedPatch x₀ s)) {B B' : ℝ≥0}
    (hunif : ∀ h ∈ Ioc 0 h₀,
      HolderOnWith B γ (fun x => h⁻¹ • (D2U (x + h • e 1) - D2U x)) (rrClosedPatch x₀ s) ∧
      ∀ x ∈ rrClosedPatch x₀ s, ‖h⁻¹ • (D2U (x + h • e 1) - D2U x)‖ ≤ B') (i : Fin 2) :
    RBHolderC γ (rrClosedPatch x₀ s) 1 ℝ (fun x => D2U x (e 1) (e i)) := by
  have hOS : rrPatch x₀ s ⊆ rrClosedPatch x₀ s := rrPatch_subset_rrClosedPatch x₀ s
  have hO : IsOpen (rrPatch x₀ s) := isOpen_rrPatch x₀ s
  have hSQ : rrClosedPatch x₀ s ⊆ Q := fun x hx => by
    simpa using hshift x hx 0 ⟨le_rfl, hh₀.le⟩
  have hnpos : ∀ n : ℕ, 0 < h₀ / (n + 1) := fun n => by positivity
  have hnle : ∀ n : ℕ, h₀ / (n + 1) ≤ h₀ := fun n =>
    div_le_self hh₀.le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hmem : ∀ n : ℕ, h₀ / (n + 1) ∈ Ioc 0 h₀ := fun n => ⟨hnpos n, hnle n⟩
  have hdVd : ∀ n : ℕ, ∀ x ∈ rrClosedPatch x₀ s, HasFDerivWithinAt
      (fun x => (h₀ / (n + 1))⁻¹ • (dU (x + (h₀ / (n + 1)) • e 1) - dU x))
      ((h₀ / (n + 1))⁻¹ • (D2U (x + (h₀ / (n + 1)) • e 1) - D2U x)) (rrClosedPatch x₀ s) x := by
    intro n x hx
    have hmap : ∀ y ∈ rrClosedPatch x₀ s, y + (h₀ / (n + 1)) • e 1 ∈ Q := fun y hy =>
      hshift y hy _ ⟨(hnpos n).le, hnle n⟩
    have h1 : HasFDerivWithinAt (fun y => dU (y + (h₀ / (n + 1)) • e 1))
        (D2U (x + (h₀ / (n + 1)) • e 1)) (rrClosedPatch x₀ s) x := by
      have htr : HasFDerivWithinAt (fun y : E => y + (h₀ / (n + 1)) • e 1)
          (ContinuousLinearMap.id ℝ E) (rrClosedPatch x₀ s) x :=
        ((hasFDerivAt_id x).add_const _).hasFDerivWithinAt
      have := (hdU _ (hmap x hx)).comp x htr (fun y hy => hmap y hy)
      rwa [ContinuousLinearMap.comp_id] at this
    exact (h1.sub ((hdU x (hSQ hx)).mono hSQ)).const_smul (h₀ / (n + 1))⁻¹
  set A : ℝ≥0 := max B B'
  refine rb_gradient_limit hx₀ hs hγ (w := fun x => D2U x (e 1) (e i))
    (wn := fun n x => ((h₀ / (n + 1))⁻¹ • (dU (x + (h₀ / (n + 1)) • e 1) - dU x)) (e i))
    (gn := fun n x => rbJetColumn i ((h₀ / (n + 1))⁻¹ • (D2U (x + (h₀ / (n + 1)) • e 1) - D2U x)))
    (A := A)
    ?_ ?_ ?_ ?_ ?_
  · exact ((ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (e 1)).continuous).comp_continuousOn hD2c
  · intro n q hq
    have hd := ((hdVd n q (hOS hq)).hasFDerivAt
      (mem_of_superset (hO.mem_nhds hq) hOS))
    rw [rbLin_rbJetColumn]
    exact (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp q hd
  · intro n q hq
    exact (rbJetColumn_norm_le i _).trans (((hunif _ (hmem n)).2 q hq).trans
      (by exact_mod_cast le_max_right B B'))
  · intro n
    refine HolderOnWith.of_dist_le fun x hx y hy => (rbJetColumn_dist_le i _ _).trans ?_
    refine ((hunif _ (hmem n)).1.dist_le hx hy).trans ?_
    gcongr
    exact_mod_cast le_max_left B B'
  · intro q hq
    have ht := rb_dq_tendsto (hdU q (hSQ (hOS hq))) hh₀ (hshift q (hOS hq))
    exact ((ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.tendsto _).comp ht

end PLaplaceGenus

#print axioms PLaplaceGenus.rbLin_rbJetColumn
#print axioms PLaplaceGenus.rb_tangential_hessian_limit
