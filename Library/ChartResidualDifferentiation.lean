import CoordinatePiola
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section

open Filter
open scoped Topology ContDiff

namespace PLaplaceGenus

variable {E X F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A differentiable spatial path and its differentiable affine variation can
be composed with a (C^2) outer function. At the reference path its derivative
in the variation parameter commutes with a spatial directional derivative. -/
theorem hasDerivAt_spatialFDeriv_affine_comp
    {Φ : X → F} {C W : E → X} {x : E}
    (hΦ : ContDiffAt ℝ 2 Φ (C x))
    (hC : DifferentiableAt ℝ C x) (hW : DifferentiableAt ℝ W x) (d : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (fun y => Φ (C y + t • W y)) x d)
      (fderiv ℝ (fun y => fderiv ℝ Φ (C y) (W y)) x d) 0 := by
  let u := fderiv ℝ C x d
  let w := fderiv ℝ W x d
  let D := fderiv ℝ (fderiv ℝ Φ) (C x)
  let path (t : ℝ) := C x + t • W x
  let tangent (t : ℝ) := u + t • w
  have hLine : HasDerivAt path (W x) 0 := by
    change HasDerivAt ((fun _ : ℝ => C x) + fun t : ℝ => t • W x) (W x) 0
    simpa only [id_eq, one_smul, zero_add] using (hasDerivAt_const (0 : ℝ) (C x)).add ((hasDerivAt_id (0 : ℝ)).smul_const (W x))
  have hline0 : path 0 = C x := by simp [path]
  have hTang : HasDerivAt tangent w 0 := by
    change HasDerivAt ((fun _ : ℝ => u) + fun t : ℝ => t • w) w 0
    simpa only [id_eq, one_smul, zero_add] using (hasDerivAt_const (0 : ℝ) u).add ((hasDerivAt_id (0 : ℝ)).smul_const w)
  have hΦ' : HasFDerivAt (fderiv ℝ Φ) D (C x) :=
    (hΦ.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by decide)).differentiableAt (by decide)
      |>.hasFDerivAt
  have houter := hΦ'.comp_hasDerivAt_of_eq 0 hLine hline0.symm
  have hprod := houter.clm_apply hTang
  have hlim : Tendsto path (𝓝 0) (𝓝 (C x)) := hline0 ▸ hLine.continuousAt
  have happ : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ Φ (path t) :=
    hlim.eventually <| (hΦ.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
  have heq : (fun t : ℝ => fderiv ℝ (fun y => Φ (C y + t • W y)) x d) =ᶠ[𝓝 (0 : ℝ)]
      fun t => (fderiv ℝ Φ (path t)) (tangent t) := by
    filter_upwards [happ] with t ht
    have hspatial := hC.hasFDerivAt.add (hW.hasFDerivAt.const_smul t)
    have ha := ht.hasFDerivAt.comp x hspatial
    simpa [path, tangent, u, w, Function.comp_def] using DFunLike.congr_fun ha.fderiv d
  have hlinear := (hΦ'.comp x hC.hasFDerivAt).clm_apply hW.hasFDerivAt
  have hSymm : D (W x) u = D u (W x) := hΦ.isSymmSndFDerivAt (by simp) _ _
  convert hprod.congr_of_eventuallyEq heq using 1
  simp only [Function.comp_def] at hlinear ⊢
  rw [hlinear.fderiv, hline0, show tangent 0 = u by simp [tangent], hSymm]
  simp [D, u, w, add_comm]

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- For a finite family of smooth component laws, the variation derivative
of the chart divergence is the chart divergence of the componentwise
variation. Only local identities on the open chart are required. -/
theorem hasDerivAt_coordinateDivergence_affine_comp
    {Φ : Fin 2 → X → ℝ} {C W : E₂ → X} {x : E₂}
    (hΦ : ∀ k, ContDiffAt ℝ 2 (Φ k) (C x))
    (hC : DifferentiableAt ℝ C x) (hW : DifferentiableAt ℝ W x)
    {V : ℝ → E₂ → E₂} {L : E₂ → E₂}
    (hV : ∀ t k, (fun y => V t y k) =ᶠ[𝓝 x] fun y => Φ k (C y + t • W y))
    (hL : ∀ k, (fun y => L y k) =ᶠ[𝓝 x] fun y => fderiv ℝ (Φ k) (C y) (W y)) :
    HasDerivAt (fun t => coordinateDivergence (V t) x) (coordinateDivergence L x) 0 := by
  simp only [coordinateDivergence_eq_sum]
  apply HasDerivAt.fun_sum
  intro k _
  have h := hasDerivAt_spatialFDeriv_affine_comp (hΦ k) hC hW (e k)
  have htime (t : ℝ) := DFunLike.congr_fun ((hV t k).fderiv_eq (𝕜 := ℝ)) (e k)
  have hspace := DFunLike.congr_fun ((hL k).fderiv_eq (𝕜 := ℝ)) (e k)
  rw [hspace]
  exact h.congr_of_eventuallyEq (Eventually.of_forall htime)

end PLaplaceGenus

#print axioms PLaplaceGenus.hasDerivAt_spatialFDeriv_affine_comp

#print axioms PLaplaceGenus.hasDerivAt_coordinateDivergence_affine_comp
