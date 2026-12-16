import HolomorphicTraceAnalyticPrimitive
import PlanarPoissonGradient

/-!
# Lemma 9, surface 2 analytic data: the isothermal equation of the readings

In a smooth isothermal coordinate `e` of the normalized density of `A`, a solution of
`div (A ∇u) = 0` read as `uc = u ∘ ψ` (`ψ = chartComplexIso⁻¹ ∘ e⁻¹`) satisfies
`sc Δuc + 2 ∇sc · ∇uc = 0` with `sc = (det A ∘ ψ)^{1/4}`; the complex combination of two such
readings satisfies the complex form used by `SecondSurfaceAnalyticData`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex
open scoped Manifold ContDiff Topology Laplacian

namespace PLaplaceGenus

local notation "E" => ChartPlane

/-- **Weighted form from the Liouville relation.** -/
theorem weighted_eq_zero_of_liouville {sc uc : ℂ → ℝ} {w : ℂ} (hs : ContDiffAt ℝ 2 sc w)
    (hu : ContDiffAt ℝ 2 uc w)
    (h : Δ (fun z => sc z * uc z) w = Δ sc w * uc w) :
    sc w * Δ uc w + 2 * (fderiv ℝ sc w 1 * fderiv ℝ uc w 1 + fderiv ℝ sc w I * fderiv ℝ uc w I)
      = 0 := by
  rw [hs.laplacian_fun_mul_complex hu] at h
  linear_combination h

/-- **Complex combination of two weighted real equations.** -/
theorem weighted_complex_of_real {s f g : ℂ → ℝ} {w : ℂ} (hf : ContDiffAt ℝ 2 f w)
    (hg : ContDiffAt ℝ 2 g w)
    (h1 : s w * Δ f w + 2 * (fderiv ℝ s w 1 * fderiv ℝ f w 1 + fderiv ℝ s w I * fderiv ℝ f w I)
      = 0)
    (h2 : s w * Δ g w + 2 * (fderiv ℝ s w 1 * fderiv ℝ g w 1 + fderiv ℝ s w I * fderiv ℝ g w I)
      = 0) :
    (s w : ℂ) * Δ (fun z => (f z : ℂ) + I * (g z : ℂ)) w +
      2 * ((fderiv ℝ s w 1 : ℂ) * fderiv ℝ (fun z => (f z : ℂ) + I * (g z : ℂ)) w 1 +
        (fderiv ℝ s w I : ℂ) * fderiv ℝ (fun z => (f z : ℂ) + I * (g z : ℂ)) w I) = 0 := by
  set L : ℝ →L[ℝ] ℂ := I • Complex.ofRealCLM with hL
  have hF : (fun z => (f z : ℂ)) = Complex.ofRealCLM ∘ f := rfl
  have hG : (fun z => I * (g z : ℂ)) = L ∘ g := by
    funext z; simp [hL]
  have hFc : ContDiffAt ℝ 2 (fun z => (f z : ℂ)) w := by
    rw [hF]; exact Complex.ofRealCLM.contDiff.contDiffAt.comp w hf
  have hGc : ContDiffAt ℝ 2 (fun z => I * (g z : ℂ)) w := by
    rw [hG]; exact L.contDiff.contDiffAt.comp w hg
  have hΔ : Δ (fun z => (f z : ℂ) + I * (g z : ℂ)) w = (Δ f w : ℂ) + I * (Δ g w : ℂ) := by
    have hadd := hFc.laplacian_add hGc
    have e1 : (fun z => (f z : ℂ)) + (fun z => I * (g z : ℂ)) =
        fun z => (f z : ℂ) + I * (g z : ℂ) := rfl
    rw [e1] at hadd
    rw [hadd, hF, hG, hf.laplacian_CLM_comp_left, hg.laplacian_CLM_comp_left]
    simp [hL]
  have hD : ∀ v, fderiv ℝ (fun z => (f z : ℂ) + I * (g z : ℂ)) w v =
      (fderiv ℝ f w v : ℂ) + I * (fderiv ℝ g w v : ℂ) := by
    intro v
    have hf1 : HasFDerivAt (fun z => (f z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f w)) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w (hf.differentiableAt (by norm_num)).hasFDerivAt
    have hg1 : HasFDerivAt (fun z => I * (g z : ℂ)) (L.comp (fderiv ℝ g w)) w := by
      rw [hG]; exact L.hasFDerivAt.comp w (hg.differentiableAt (by norm_num)).hasFDerivAt
    rw [(hf1.fun_add hg1).fderiv]
    simp [hL]
  rw [hΔ, hD, hD]
  have e1 : ((s w * Δ f w + 2 * (fderiv ℝ s w 1 * fderiv ℝ f w 1 +
      fderiv ℝ s w I * fderiv ℝ f w I) : ℝ) : ℂ) = 0 := by rw [h1]; simp
  have e2 : ((s w * Δ g w + 2 * (fderiv ℝ s w 1 * fderiv ℝ g w 1 +
      fderiv ℝ s w I * fderiv ℝ g w I) : ℝ) : ℂ) = 0 := by rw [h2]; simp
  push_cast at e1 e2
  linear_combination e1 + I * e2

/-- **The Liouville relation in the complex isothermal coordinate.** At a point `x` of an open
set `U` where `A` is `C²` positive definite and `e` normalizes `normalizedDensity A`, if
`div (A ∇u) (x) = 0` then `Δ(sc uc) = Δsc · uc` at `e x`, with `sc = (det A ∘ ψ)^{1/4}`,
`uc = u ∘ ψ`. -/
theorem liouville_relation_isothermal {U : Set E} (hU : IsOpen U) {A : E → Mat₂}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun y => A y i j) U) (hApos : ∀ y ∈ U, (A y).PosDef)
    {e : ℂ ≃ₜ ℂ} (he : Differentiable ℝ e)
    (heU : ContDiffOn ℝ 2 (fun y => e (chartComplexIso y)) U)
    (hN : ∀ y ∈ U, let P := complexRealJacobian (fderiv ℝ e (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * normalizedDensity (A y) * Pᵀ) = 1)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U) {x : E} (hx : x ∈ U)
    (hdiv : coordinateDivergence (fun y => WithLp.toLp 2
        (A y *ᵥ fun j => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ j))) x = 0) :
    Δ (fun z => √(√(A (chartComplexIso.symm (e.symm z))).det) *
        u (chartComplexIso.symm (e.symm z))) (e (chartComplexIso x)) =
      Δ (fun z => √(√(A (chartComplexIso.symm (e.symm z))).det)) (e (chartComplexIso x)) *
        u (chartComplexIso.symm (e.symm (e (chartComplexIso x)))) := by
  have key := coordinateDivergence_conjChart_eq_liouville hU hA hApos he heU hN hu hx
  simp only at key
  rw [hdiv] at key
  set ψ : E → E := fun z => chartComplexIso.symm (e.symm (chartComplexIso z)) with hψ
  set φx := chartComplexIso.symm (e (chartComplexIso x)) with hφx
  set σ' : E → ℝ := fun z => √(A (ψ z)).det with hσ'
  have hdet : 0 < (complexRealJacobian (fderiv ℝ e (chartComplexIso x))).det := (hN x hx).1
  have hσpos : 0 < √(σ' φx) := by
    simp only [hσ', hψ, hφx, LinearIsometryEquiv.apply_symm_apply, Homeomorph.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
    exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (hApos x hx).det_pos)
  have hk : Δ (fun z => √(σ' z) * u (ψ z)) φx =
      liouvillePotential σ' φx * (√(σ' φx) * u (ψ φx)) := by
    have h0 := key.symm
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hdet.ne'
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hσpos.ne'
    exact sub_eq_zero.1 h
  rw [liouvillePotential] at hk
  have hk2 : Δ (fun z => √(σ' z) * u (ψ z)) φx = Δ (fun z => √(σ' z)) φx * u (ψ φx) := by
    rw [hk]; field_simp
  have hcomp : ∀ F : E → ℝ, Δ (F ∘ (chartComplexIso.symm : ℂ ≃ₗᵢ[ℝ] E)) (e (chartComplexIso x)) =
      Δ F φx := by
    intro F
    rw [TauCeti.laplacian_comp_linearIsometryEquiv_right]
    rfl
  have h1 := hcomp (fun z => √(σ' z) * u (ψ z))
  have h2 := hcomp (fun z => √(σ' z))
  have hψc : ∀ z : ℂ, ψ (chartComplexIso.symm z) = chartComplexIso.symm (e.symm z) := by
    intro z; simp [hψ]
  have e1 : ((fun z => √(σ' z) * u (ψ z)) ∘ (chartComplexIso.symm : ℂ ≃ₗᵢ[ℝ] E)) =
      fun z => √(√(A (chartComplexIso.symm (e.symm z))).det) *
        u (chartComplexIso.symm (e.symm z)) := by
    funext z; simp only [Function.comp_apply, hσ', hψc]
  have e2 : ((fun z => √(σ' z)) ∘ (chartComplexIso.symm : ℂ ≃ₗᵢ[ℝ] E)) =
      fun z => √(√(A (chartComplexIso.symm (e.symm z))).det) := by
    funext z; simp only [Function.comp_apply, hσ', hψc]
  rw [e1] at h1
  rw [e2] at h2
  rw [h1, h2, hk2]
  congr 1
  simp [hψ, hφx]

end PLaplaceGenus

#print axioms PLaplaceGenus.weighted_eq_zero_of_liouville
#print axioms PLaplaceGenus.weighted_complex_of_real
#print axioms PLaplaceGenus.liouville_relation_isothermal
