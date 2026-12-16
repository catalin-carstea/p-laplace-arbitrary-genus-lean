import WolffEllipticBallPatch
import WolffChartDistributionH4

noncomputable section

set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric TauCeti TauCeti.PDE
open scoped ContDiff NNReal Gradient Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => (E →L[ℝ] ℝ)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

local instance : SeminormedAddCommGroup (G →L[ℝ] E) := inferInstance
local instance : NormedSpace ℝ (G →L[ℝ] E) := inferInstance

private theorem eqOn_fderiv_of_open {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : IsOpen S) {f g : E → F} (h : EqOn f g S) :
    EqOn (fderiv ℝ f) (fderiv ℝ g) S := by
  intro x hx
  have hN : ∀ᶠ q in 𝓝 x, q ∈ S := hS.mem_nhds hx
  have he : f =ᶠ[𝓝 x] g := hN.mono fun q hq => h hq
  exact he.fderiv_eq

private theorem eqOn_gradient_of_open {S : Set E} (hS : IsOpen S)
    {f g : E → ℝ} (h : EqOn f g S) : EqOn (∇ f) (∇ g) S := by
  intro x hx
  unfold gradient
  rw [eqOn_fderiv_of_open hS h hx]

private theorem eqOn_coordinateDivergence_of_open {S : Set E} (hS : IsOpen S)
    {f g : E → E} (h : EqOn f g S) : EqOn (coordinateDivergence f) (coordinateDivergence g) S := by
  intro x hx
  simp only [coordinateDivergence_eq_sum]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun L : E →L[ℝ] ℝ => L (e i))
      (eqOn_fderiv_of_open hS (fun _ hz => congrArg (fun y : E => y i) (h hz)) hx)

/-- The hypotheses on the actual rescaled coefficients before smoothing
outside the test ball. The common norm and first derivative bound are
needed on the larger ball only for the principal cutoff extension. -/
structure LocalRescaledDriftBounds (R lo hi M Czero Cdrift M₀ M₁ : ℝ)
    (A : E → G →L[ℝ] E) (b : E → E) (c : E → ℝ) : Prop where
  principal_smooth : ContDiffOn ℝ ∞ A (ball 0 R)
  drift_smooth : ContDiffOn ℝ ∞ b (ball 0 R)
  mass_smooth : ContDiffOn ℝ ∞ c (ball 0 R)
  elliptic : UniformlyEllipticOn (ball 0 R) (fun x i j => transposeTestCoefficient A i j x) lo hi
  principal_norm : ∀ x ∈ ball 0 R, ‖A x‖ ≤ M₀
  principal_derivative : ∀ x ∈ ball 0 R, ‖fderiv ℝ A x‖ ≤ M₁
  mixed_mass : ∀ x ∈ (ballOpens 0 2 : Set E), |coordinateDivergence b x - c x| ≤ Czero
  mixed_drift : ∀ i : Fin 2, ∀ x ∈ (ballOpens 0 2 : Set E), |b x i| ≤ Cdrift
  principal_jets : ∀ (l i j : Fin 2),
    let p (x : E) := fderiv ℝ (transposeTestCoefficient A i j) x (e l)
    let s (x : E) := fderiv ℝ p x (e i)
    ∀ x ∈ ballOpens 0 (3 / 2), |p x| ≤ M ∧ ‖∇ p x‖ ≤ M ∧ |s x| ≤ M ∧ ‖∇ s x‖ ≤ M
  drift_jets : ∀ j x, x ∈ ballOpens 0 (3 / 2) →
    |b x j| ≤ M ∧ ‖∇ (fun y => b y j) x‖ ≤ M ∧
      ∀ i : Fin 2, ‖∇ (fun y => fderiv ℝ (fun z => b z j) y (e i)) x‖ ≤ M
  mass_jets : ∀ x ∈ ballOpens 0 (3 / 2), |c x| ≤ M ∧ ‖∇ c x‖ ≤ M ∧
    ∀ i : Fin 2, ‖∇ (fun y => fderiv ℝ c y (e i)) x‖ ≤ M

/-- Convert common local coefficient bounds into the global smooth extension
certificate used by the H⁴ interior estimate. All derivatives on the test
ball are unchanged, and ellipticity is retained by convex interpolation. -/
theorem exists_rescaledDriftBounds_of_local
    {R : ℝ} (hR : 2 < R) (lo hi M Czero Cdrift M₀ M₁ : ℝ) :
    ∃ (K : Fin 2 → Fin 2 → ℝ≥0) (Kform : ℝ≥0),
      ∀ (A : E → G →L[ℝ] E) (b : E → E) (c : E → ℝ),
        LocalRescaledDriftBounds R lo hi M Czero Cdrift M₀ M₁ A b c →
        ∃ (A' : E → G →L[ℝ] E) (b' : E → E) (c' : E → ℝ),
          RescaledDriftBounds lo hi M Czero Cdrift K K Kform A' b' c' ∧
          EqOn A' A (ball 0 2) ∧ EqOn b' b (ball 0 2) ∧ EqOn c' c (ball 0 2) := by
  obtain ⟨K, Kform, hPatch⟩ := exists_uniform_elliptic_ball_patch (0 : E)
    (by norm_num) hR lo hi M₀ M₁
  obtain ⟨_, _, hCut⟩ := @exists_forall_contDiff_cutoff_closedBall E _ _ _
  obtain ⟨χ, hχ, _, hχeq, hχs, _, _⟩ :=
    hCut 0 (by norm_num : (0 : ℝ) ≤ 2) (show 2 < (2 + R) / 2 by linarith)
  have hts : tsupport χ ⊆ ball (0 : E) R := hχs.trans (closedBall_subset_ball (by linarith))
  refine ⟨K, Kform, ?_⟩
  intro A b c h
  obtain ⟨A', hA', hAe, hEll, hLform, hLe, hDe⟩ :=
    hPatch A h.principal_smooth h.principal_norm h.principal_derivative h.elliptic
  let b' (x : E) := χ x • b x
  let c' (x : E) := χ x • c x
  have hb' : ContDiff ℝ ∞ b' := h.drift_smooth.contDiff_smul_of_tsupport_subset
    isOpen_ball hχ.contDiffOn hts
  have hc' : ContDiff ℝ ∞ c' := h.mass_smooth.contDiff_smul_of_tsupport_subset
    isOpen_ball hχ.contDiffOn hts
  have hbe : EqOn b' b (ball 0 2) := by
    intro x hx
    change χ x • b x = _
    have he : χ x = (1 : ℝ) := hχeq (ball_subset_closedBall hx)
    rw [he, one_smul]
  have hce : EqOn c' c (ball 0 2) := by
    intro x hx
    change χ x • c x = _
    have he : χ x = (1 : ℝ) := hχeq (ball_subset_closedBall hx)
    rw [he, one_smul]
  have hSmall : (ballOpens 0 (3 / 2) : Set E) ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  have hAb (i j : Fin 2) :
      EqOn (transposeTestCoefficient A' i j) (transposeTestCoefficient A i j) (ball 0 2) :=
    fun _ hx => congrArg (fun B : G →L[ℝ] E => B (EuclideanSpace.proj i) j) (hAe hx)
  have hbcomp (j : Fin 2) :
      EqOn (fun x => b' x j) (fun x => b x j) (ball 0 2) :=
    fun _ hx => congrArg (fun v : E => v j) (hbe hx)
  have hp {f g : E → ℝ} (hEq : EqOn f g (ball 0 2)) (l : Fin 2) :
      EqOn (fun x => fderiv ℝ f x (e l)) (fun x => fderiv ℝ g x (e l)) (ball 0 2) :=
    fun _ hx => congrArg (fun T : E →L[ℝ] ℝ => T (e l)) (eqOn_fderiv_of_open isOpen_ball hEq hx)
  refine ⟨A', b', c', ?_, hAe, hbe, hce⟩
  refine ⟨hA', hb', hc', hEll, hLform, hLe, hDe, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [eqOn_coordinateDivergence_of_open isOpen_ball hbe hx, hce hx]
    exact h.mixed_mass x hx
  · intro i x hx
    rw [hbe hx]
    exact h.mixed_drift i x hx
  · intro l i j p s x hx
    have hx' := hSmall hx
    have hpA := hp (hAb i j) l
    have hsA := hp hpA i
    have hP0 := hpA hx'
    have hP1 := eqOn_gradient_of_open isOpen_ball hpA hx'
    have hS0 := hsA hx'
    have hS1 := eqOn_gradient_of_open isOpen_ball hsA hx'
    dsimp only [p, s]
    dsimp only at hP0 hS0
    rw [hP0, hP1, hS0, hS1]
    exact h.principal_jets l i j x hx
  · intro j x hx
    have hx' := hSmall hx
    have hJ := h.drift_jets j x hx
    refine ⟨?_, ?_, ?_⟩
    · rw [hbe hx']
      exact hJ.1
    · rw [eqOn_gradient_of_open isOpen_ball (hbcomp j) hx']
      exact hJ.2.1
    · intro i
      rw [eqOn_gradient_of_open isOpen_ball (hp (hbcomp j) i) hx']
      exact hJ.2.2 i
  · intro x hx
    have hx' := hSmall hx
    have hJ := h.mass_jets x hx
    refine ⟨?_, ?_, ?_⟩
    · rw [hce hx']
      exact hJ.1
    · rw [eqOn_gradient_of_open isOpen_ball hce hx']
      exact hJ.2.1
    · intro i
      rw [eqOn_gradient_of_open isOpen_ball (hp hce i) hx']
      exact hJ.2.2 i

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_rescaledDriftBounds_of_local
