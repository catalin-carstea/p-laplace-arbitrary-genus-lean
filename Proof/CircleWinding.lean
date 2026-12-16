import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith

open unitInterval
namespace PLaplaceGenus

theorem circle_lift_exists {z w : Circle} (γ : Path z w) :
    ∃ f : C(I, ℝ), Circle.exp ∘ f = γ := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective z
  let f := Circle.isCoveringMap_exp.liftPath γ a (γ.source.trans ha.symm)
  exact ⟨f, Circle.isCoveringMap_exp.liftPath_lifts γ a (γ.source.trans ha.symm)⟩

theorem circle_lift_increment {z : Circle} (γ : Path z z) (f : C(I, ℝ))
    (hf : Circle.exp ∘ f = γ) : ∃ n : ℤ, f 1 - f 0 = n * (2 * Real.pi) := by
  have heq : Circle.exp (f 1) = Circle.exp (f 0) := by
    exact ((congrFun hf 1).trans γ.target).trans (((congrFun hf 0).trans γ.source).symm)
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp heq
  exact ⟨n, by linarith⟩

noncomputable def circleLift {z w : Circle} (γ : Path z w) : C(I, ℝ) := (circle_lift_exists γ).choose

theorem circleLift_spec {z w : Circle} (γ : Path z w) : Circle.exp ∘ circleLift γ = γ :=
  (circle_lift_exists γ).choose_spec

/-- Integer degree defined by the endpoint increment of a real lift. -/
noncomputable def circleWinding {z : Circle} (γ : Path z z) : ℤ :=
  (circle_lift_increment γ (circleLift γ) (circleLift_spec γ)).choose

theorem circleWinding_increment {z : Circle} (γ : Path z z) :
    circleLift γ 1 - circleLift γ 0 = (circleWinding γ : ℝ) * (2 * Real.pi) :=
  (circle_lift_increment γ (circleLift γ) (circleLift_spec γ)).choose_spec

theorem circleLift_increment_eq {z w : Circle} (γ : Path z w) (f : C(I, ℝ))
    (hf : Circle.exp ∘ f = γ) :
    f 1 - f 0 = circleLift γ 1 - circleLift γ 0 := by
  have hcomp : Circle.exp ∘ (fun t : I => f t) = Circle.exp ∘ (fun t : I => circleLift γ t + (f 0 - circleLift γ 0)) := by
    have hδ : Circle.exp (f 0 - circleLift γ 0) = 1 := by
      rw [Circle.exp_sub]
      have h₁ : Circle.exp (f 0) = z := (congrFun hf 0).trans γ.source
      have h₂ : Circle.exp (circleLift γ 0) = z := (congrFun (circleLift_spec γ) 0).trans γ.source
      rw [h₁, h₂]
      simp
    funext t
    change Circle.exp (f t) = Circle.exp (circleLift γ t + (f 0 - circleLift γ 0))
    rw [Circle.exp_add, hδ, mul_one]
    exact (congrFun hf t).trans (congrFun (circleLift_spec γ) t).symm
  have hinit : f 0 = circleLift γ 0 + (f 0 - circleLift γ 0) := by ring
  have heq := Circle.isCoveringMap_exp.eq_of_comp_eq f.continuous
    ((circleLift γ).continuous.add continuous_const) hcomp 0 hinit
  have he := congrFun heq 1
  change f 1 = circleLift γ 1 + (f 0 - circleLift γ 0) at he
  linarith

theorem circleWinding_eq_increment {z : Circle} (γ : Path z z) (f : C(I, ℝ))
    (hf : Circle.exp ∘ f = γ) :
    (circleWinding γ : ℝ) = (f 1 - f 0) / (2 * Real.pi) := by
  rw [circleLift_increment_eq γ f hf, circleWinding_increment]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  exact (mul_div_cancel_right₀ _ hpi).symm

/-- Winding is invariant under a free homotopy through loops, whose
basepoint is permitted to move. -/
theorem circleWinding_free_homotopy {z z' : Circle} (γ : Path z z) (η : Path z' z')
    (H : C(I × I, Circle)) (h0 : ∀ t, H (0, t) = γ t)
    (h1 : ∀ t, H (1, t) = η t) (hloop : ∀ s, H (s, 0) = H (s, 1)) :
    circleWinding γ = circleWinding η := by
  obtain ⟨f, hf⟩ := circle_lift_exists γ
  have hf0 : ∀ t, H (0, t) = Circle.exp (f t) := fun t => (h0 t).trans (congrFun hf t).symm
  let F := Circle.isCoveringMap_exp.liftHomotopy H f hf0
  have hF (s t : I) : Circle.exp (F (s, t)) = H (s, t) :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f hf0) (s, t)
  have hF0 (t : I) : F (0, t) = f t := Circle.isCoveringMap_exp.liftHomotopy_zero H f hf0 t
  let d := f 1 - f 0
  have hd : Circle.exp d = 1 := by
    dsimp [d]
    have hf1 : Circle.exp (f 1) = z := (congrFun hf 1).trans γ.target
    have hf0' : Circle.exp (f 0) = z := (congrFun hf 0).trans γ.source
    rw [Circle.exp_sub, hf1, hf0']
    simp
  have hcomp : Circle.exp ∘ (fun s : I => F (s, 1)) = Circle.exp ∘ (fun s : I => F (s, 0) + d) := by
    funext s
    change Circle.exp (F (s, 1)) = Circle.exp (F (s, 0) + d)
    rw [Circle.exp_add, hd, mul_one, hF, hF, hloop]
  have hinitial : F (0, 1) = F (0, 0) + d := by
    rw [hF0, hF0]
    dsimp [d]
    ring
  have hEq : (fun s : I => F (s, 1)) = fun s => F (s, 0) + d :=
    Circle.isCoveringMap_exp.eq_of_comp_eq
      (F.continuous.comp (by fun_prop)) ((F.continuous.comp (by fun_prop)).add continuous_const) hcomp 0 hinitial
  let g : C(I, ℝ) := ⟨fun t => F (1, t), F.continuous.comp (by fun_prop)⟩
  have hg : Circle.exp ∘ g = η := by
    funext t
    exact (hF 1 t).trans (h1 t)
  have hinc : g 1 - g 0 = f 1 - f 0 := by
    have hh := congrFun hEq 1
    change g 1 = g 0 + d at hh
    dsimp [d] at hh
    linarith
  apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
  rw [circleWinding_eq_increment γ f hf, circleWinding_eq_increment η g hg, hinc]

#print axioms circleWinding_free_homotopy
#print axioms circle_lift_exists
#print axioms circle_lift_increment
#print axioms circleWinding_eq_increment
end PLaplaceGenus
