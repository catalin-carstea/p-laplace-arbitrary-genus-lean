import WolffRescaledCoefficientPatch
import WolffClassicalAffineJets

noncomputable section

set_option maxHeartbeats 7800000
set_option synthInstance.maxHeartbeats 215000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric TauCeti TauCeti.PDE
open scoped ContDiff Gradient NNReal Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => (E →L[ℝ] ℝ)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

local instance : SeminormedAddCommGroup (G →L[ℝ] E) := inferInstance
local instance : NormedSpace ℝ (G →L[ℝ] E) := inferInstance

private theorem scalar_jet_norm_gradient (f : E → ℝ) (x : E) :
    ‖∇ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [norm_iteratedFDeriv_one, gradient, LinearIsometryEquiv.norm_map]

private theorem coordinate_jet_bound {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (i : Fin 2) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ f y (e i)) x‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  simpa only [(EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i, one_mul] using
    norm_iteratedFDeriv_directional_le hf (e i) n

private theorem scalar_jet_one {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    {M : ℝ} (h : ∀ n ≤ 2, ‖iteratedFDeriv ℝ n f x‖ ≤ M) :
    |f x| ≤ M ∧ ‖∇ f x‖ ≤ M ∧ ∀ i : Fin 2,
      ‖∇ (fun y => fderiv ℝ f y (e i)) x‖ ≤ M := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h 0 (by decide)
  · rw [scalar_jet_norm_gradient]
    exact h 1 (by decide)
  · intro i
    rw [scalar_jet_norm_gradient]
    exact (coordinate_jet_bound hf i 1).trans (h 2 le_rfl)

private theorem scalar_jet_two {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    {M : ℝ} (h : ∀ n ≤ 3, ‖iteratedFDeriv ℝ n f x‖ ≤ M) (l i : Fin 2) :
    let p (x : E) := fderiv ℝ f x (e l)
    let s (x : E) := fderiv ℝ p x (e i)
    |p x| ≤ M ∧ ‖∇ p x‖ ≤ M ∧ |s x| ≤ M ∧ ‖∇ s x‖ ≤ M := by
  intro p s
  have hp : ContDiffAt ℝ ∞ p x :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hP (n : ℕ) (hn : n ≤ 2) : ‖iteratedFDeriv ℝ n p x‖ ≤ M :=
    (coordinate_jet_bound hf l n).trans (h (n + 1) (by omega))
  have hS (n : ℕ) (hn : n ≤ 1) : ‖iteratedFDeriv ℝ n s x‖ ≤ M :=
    (coordinate_jet_bound hp i n).trans (hP (n + 1) (by omega))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hP 0 (by decide)
  · rw [scalar_jet_norm_gradient]
    exact hP 1 (by decide)
  · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hS 0 (by decide)
  · rw [scalar_jet_norm_gradient]
    exact hS 1 le_rfl

/-- Bounds on ordinary rescaled Fréchet derivative norms give the jet
hypotheses of the drift estimate, with mixed mass bound three times the
common scalar bound in dimension two. -/
theorem LocalRescaledDriftBounds.of_iteratedFDeriv_bounds
    {R lo hi M M₀ M₁ : ℝ} (hR : 2 < R)
    {A : E → G →L[ℝ] E} {b : E → E} {c : E → ℝ}
    (hA : ContDiffOn ℝ ∞ A (ball 0 R))
    (hb : ContDiffOn ℝ ∞ b (ball 0 R))
    (hc : ContDiffOn ℝ ∞ c (ball 0 R))
    (hell : UniformlyEllipticOn (ball 0 R) (fun x i j => transposeTestCoefficient A i j x) lo hi)
    (hA₀ : ∀ x ∈ ball 0 R, ‖A x‖ ≤ M₀)
    (hA₁ : ∀ x ∈ ball 0 R, ‖fderiv ℝ A x‖ ≤ M₁)
    (hAJ : ∀ i j (n : ℕ), n ≤ 3 → ∀ x ∈ ball (0 : E) 2,
      ‖iteratedFDeriv ℝ n (transposeTestCoefficient A i j) x‖ ≤ M)
    (hbJ : ∀ i (n : ℕ), n ≤ 2 → ∀ x ∈ ball (0 : E) 2,
      ‖iteratedFDeriv ℝ n (fun y => b y i) x‖ ≤ M)
    (hcJ : ∀ (n : ℕ), n ≤ 2 → ∀ x ∈ ball (0 : E) 2,
      ‖iteratedFDeriv ℝ n c x‖ ≤ M) :
    LocalRescaledDriftBounds R lo hi M (3 * M) M M₀ M₁ A b c := by
  have hTwo : ball (0 : E) 2 ⊆ ball 0 R := ball_subset_ball hR.le
  have hSmall : (ballOpens 0 (3 / 2) : Set E) ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  have hAS (i j : Fin 2) : ContDiffOn ℝ ∞ (transposeTestCoefficient A i j) (ball 0 R) := by
    let P : E →L[ℝ] ℝ := EuclideanSpace.proj j
    change ContDiffOn ℝ ∞ (P ∘ fun y => A y (EuclideanSpace.proj i)) (ball 0 R)
    exact P.contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)
  have hbS (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => b y i) (ball 0 R) := by
    let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
    change ContDiffOn ℝ ∞ (P ∘ b) (ball 0 R)
    exact P.contDiff.comp_contDiffOn hb
  refine ⟨hA, hb, hc, hell, hA₀, hA₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hc₀ : |c x| ≤ M := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hcJ 0 (by decide) x hx
    have hB₁ (i : Fin 2) : |fderiv ℝ (fun y => b y i) x (e i)| ≤ M := by
      have hD := coordinate_jet_bound ((hbS i).contDiffAt (isOpen_ball.mem_nhds (hTwo hx))) i 0
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hD
      exact hD.trans (hbJ i 1 (by decide) x hx)
    rw [coordinateDivergence_eq_sum, Fin.sum_univ_two]
    let v (i : Fin 2) := fderiv ℝ (fun y => b y i) x (e i)
    change |v 0 + v 1 - c x| ≤ 3 * M
    calc
      _ ≤ |v 0 + v 1| + |c x| := abs_sub _ _
      _ ≤ (|v 0| + |v 1|) + |c x| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (M + M) + M := add_le_add (add_le_add (hB₁ 0) (hB₁ 1)) hc₀
      _ = _ := by ring
  · intro i x hx
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hbJ i 0 (by decide) x hx
  · intro l i j p s x hx
    have hx₂ := hSmall hx
    exact scalar_jet_two ((hAS i j).contDiffAt (isOpen_ball.mem_nhds (hTwo hx₂)))
      (fun n hn => hAJ i j n hn x hx₂) l i
  · intro j x hx
    have hx₂ := hSmall hx
    exact scalar_jet_one ((hbS j).contDiffAt (isOpen_ball.mem_nhds (hTwo hx₂)))
      (fun n hn => hbJ j n hn x hx₂)
  · intro x hx
    have hx₂ := hSmall hx
    exact scalar_jet_one (hc.contDiffAt (isOpen_ball.mem_nhds (hTwo hx₂)))
      (fun n hn => hcJ n hn x hx₂)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.LocalRescaledDriftBounds.of_iteratedFDeriv_bounds
