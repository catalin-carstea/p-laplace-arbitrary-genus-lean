import ReflectedHalfBallSchauder
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set
open scoped Topology ContDiff

namespace PLaplaceGenus

section Tangential

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function vanishing on a flat face has zero derivative in every
direction tangent to the face. A one-sided Fréchet derivative suffices. -/
theorem flatTangentDerivative_eq_zero_of_vanish
    (ℓ : E →L[ℝ] ℝ) {U : Set E} (hU : IsOpen U) {f : E → F}
    (hzero : ∀ y ∈ U, ℓ y = 0 → f y = 0)
    {x v : E} (hx : x ∈ U) (hx₀ : ℓ x = 0) (hv : ℓ v = 0)
    {D : E →L[ℝ] F} (hD : HasFDerivWithinAt f D (flatPositive ℓ U) x) :
    D v = 0 := by
  let line (t : ℝ) := x + t • v
  have hline : HasDerivAt line v 0 := by
    change HasDerivAt ((fun _ : ℝ => x) + fun t : ℝ => t • v) v 0
    simpa only [id_eq, one_smul, zero_add] using
      (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hline₀ : line 0 = x := by simp [line]
  have hface (t : ℝ) : ℓ (line t) = 0 := by simp [line, hx₀, hv]
  have hUline : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ U := by
    apply hline.continuousAt.eventually
    rw [hline₀]
    exact hU.mem_nhds hx
  have hmaps : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ flatPositive ℓ U :=
    hUline.mono fun t ht => ⟨ht, (hface t).ge⟩
  have hs := hD.comp_hasDerivAt_of_eq 0 hline hmaps hline₀.symm
  have he : f ∘ line =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 :=
    hUline.mono fun t ht => hzero _ ht (hface t)
  exact hs.unique ((hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq he)

end Tangential

local notation "E" => EuclideanSpace ℝ (Fin 2)

def flatCoordinateL (k : Fin 2) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap

@[simp] theorem flatCoordinateL_apply (k : Fin 2) (x : E) : flatCoordinateL k x = x k := rfl

private theorem flatReflection_normal (k : Fin 2) :
    flatReflection k (EuclideanSpace.single k (1 : ℝ)) = -EuclideanSpace.single k (1 : ℝ) := by
  ext j
  by_cases h : j = k <;> simp [flatReflection_coord, h]

/-- At a flat Dirichlet face the first derivative is odd under reflection.
The Hessian has the same parity when the pure normal Hessian entry
vanishes. The tangential entries vanish by differentiating the boundary
value on the face. -/
theorem flatDirichletJet_reflection_parity
    (k : Fin 2) {U : Set E} (hU : IsOpen U)
    {u : E → ℝ} {D : E → E →L[ℝ] ℝ} {H : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hzero : ∀ x ∈ U, x k = 0 → u x = 0)
    (hD : ∀ x ∈ flatPositive (flatCoordinateL k) U,
      HasFDerivWithinAt u (D x) (flatPositive (flatCoordinateL k) U) x)
    (hH : ∀ x ∈ flatPositive (flatCoordinateL k) U,
      HasFDerivWithinAt D (H x) (flatPositive (flatCoordinateL k) U) x)
    {x : E} (hx : x ∈ U) (hx₀ : x k = 0)
    (hNN : H x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) = 0) :
    (∀ a, D x a = -D x (flatReflection k a)) ∧
      ∀ a b, H x a b = -H x (flatReflection k a) (flatReflection k b) := by
  let ℓ := flatCoordinateL k
  let ν := EuclideanSpace.single k (1 : ℝ)
  let R := flatReflection k
  have hDtan (a : E) (ha : a k = 0) : D x a = 0 :=
    flatTangentDerivative_eq_zero_of_vanish ℓ hU hzero hx hx₀ ha (hD x ⟨hx, hx₀.ge⟩)
  have hHtan (a b : E) (ha : a k = 0) (hb : b k = 0) : H x a b = 0 := by
    let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ b
    have hzD (y : E) (hy : y ∈ U) (hy₀ : ℓ y = 0) : D y b = 0 :=
      flatTangentDerivative_eq_zero_of_vanish ℓ hU hzero hy hy₀ hb (hD y ⟨hy, hy₀.ge⟩)
    have hdD : HasFDerivWithinAt (fun y => D y b) (ev.comp (H x)) (flatPositive ℓ U) x :=
      ev.hasFDerivAt.comp_hasFDerivWithinAt x (hH x ⟨hx, hx₀.ge⟩)
    exact flatTangentDerivative_eq_zero_of_vanish ℓ hU hzD hx hx₀ ha hdD
  let tang (w : E) := w - w k • ν
  have htan (w : E) : tang w k = 0 := by
    simp [tang, ν]
  have hdec (w : E) : w = tang w + w k • ν := (sub_add_cancel _ _).symm
  have hRdec (w : E) : R w = tang w - w k • ν := by
    conv_lhs => rw [hdec w]
    rw [map_add, map_smul, flatReflection_apply_of_zero k (htan w),
      flatReflection_normal, smul_neg, sub_eq_add_neg]
  constructor
  · intro a
    calc
      D x a = D x (tang a + a k • ν) := congrArg (D x) (hdec a)
      _ = -D x (R a) := by
        simp [hRdec, hDtan _ (htan a)]
  · intro a b
    calc
      H x a b = H x (tang a + a k • ν) (tang b + b k • ν) :=
        congrArg₂ (fun v w => H x v w) (hdec a) (hdec b)
      _ = -H x (R a) (R b) := by
        simp [hRdec, hHtan _ _ (htan a) (htan b), hNN, ν]
        ring

end PLaplaceGenus

#print axioms PLaplaceGenus.flatTangentDerivative_eq_zero_of_vanish
#print axioms PLaplaceGenus.flatDirichletJet_reflection_parity
