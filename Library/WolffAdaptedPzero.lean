import WolffAdaptedPzeroPiola
import WolffDevelopedActualProfile

noncomputable section

open Function Filter Set Matrix TopologicalSpace InnerProductSpace
open scoped ContDiff Topology Matrix Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem developed_gradient_pullback
    {U : E → ℝ} {Φ : E → E} {x : E}
    (hU : DifferentiableAt ℝ U (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) :
    gradient (U ∘ Φ) x =
      WithLp.toLp 2 ((euclideanJacobian (fderiv ℝ Φ x))ᵀ *ᵥ
        WithLp.ofLp (gradient U (Φ x))) := by
  have ha : gradient (U ∘ Φ) x = (fderiv ℝ Φ x).adjoint (gradient U (Φ x)) := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, inner_gradient_left, inner_gradient_left,
      (hU.hasFDerivAt.comp x hΦ.hasFDerivAt).fderiv]
    rfl
  apply WithLp.ofLp_injective
  rw [ha, ofLp_adjoint_eq_transpose_mulVec, WithLp.ofLp_toLp]

/-- The developed profile read and the actual coframe transpose give the
adapted normalized background covector of the manuscript. -/
theorem wolffAdaptedBackgroundCovector_of_profile
    {h : ℝ} (hh : 0 < h) (V : ℝ × (E × ℝ) → ℝ) (hV : ContDiff ℝ ∞ V)
    {U : E → ℝ} {Φ : E → E} {a : E → E} {P : E → Mat₂} {x : E}
    (hU : DifferentiableAt ℝ U (Φ x)) (hΦ : DifferentiableAt ℝ Φ x)
    (hUread : U ∘ Φ =ᶠ[𝓝 x] wolffDevelopedProfileFunction h V)
    (hP : P (Φ x) = euclideanJacobian (fderiv ℝ Φ x))
    (ha : a (Φ x) = (h * Real.exp (-(Φ x 0 / h))) •
      WithLp.toLp 2 ((P (Φ x))ᵀ *ᵥ WithLp.ofLp (gradient U (Φ x)))) :
    a (Φ x) = Real.exp ((x 0 - Φ x 0) / h) •
      wolffDevelopedProfileCovector h V (wolffDevelopedFastGraph h x) := by
  rw [ha, hP, ← developed_gradient_pullback hU hΦ, hUread.gradient_eq,
    wolffDevelopedProfile_gradient hh V hV x, smul_smul]
  have he :
      (h * Real.exp (-(Φ x 0 / h))) * (h⁻¹ * Real.exp (x 0 / h)) =
        Real.exp ((x 0 - Φ x 0) / h) := by
    rw [show (x 0 - Φ x 0) / h = -(Φ x 0 / h) + x 0/h by ring, Real.exp_add]
    field_simp [hh.ne']
  rw [he]

/-- Equation Pzero, for the actual joint profile and the actual chart
transition. The tested normalization and metric flux are the same maps
used by the physical weak equation. -/
theorem wolffAdaptedBackgroundFlux_eq_Pzero
    {p h κ : ℝ} (hp : 1 < p) (hh : 0 < h) (hκ : 0 < κ)
    (J : E → E) (hJ : ContDiff ℝ ∞ J) (V : ℝ × (E × ℝ) → ℝ) (hV : ContDiff ℝ ∞ V)
    {O O' : Opens E} (Φ : E → E) (hΦ : ContDiffOn ℝ 2 Φ O) (hMap : MapsTo Φ O O')
    (U : E → ℝ) (hU : ∀ y ∈ O', DifferentiableAt ℝ U y)
    (hUread : EqOn (U ∘ Φ) (wolffDevelopedProfileFunction h V) O)
    (γ γ' : E → ℝ) (hγ : ∀ x ∈ O, DifferentiableAt ℝ γ x) (hγpos : ∀ x ∈ O, 0 < γ x)
    (hγread : EqOn (γ' ∘ Φ) γ O)
    (P : E → Mat₂) (hP : EqOn (P ∘ Φ) (fun y => euclideanJacobian (fderiv ℝ Φ y)) O)
    (hdet : ∀ x ∈ O, 0 < (P (Φ x)).det)
    (a : E → E)
    (ha : ∀ x ∈ O, a (Φ x) = (h * Real.exp (-(Φ x 0 / h))) •
      WithLp.toLp 2 ((P (Φ x))ᵀ *ᵥ WithLp.ofLp (gradient U (Φ x))))
    (hRad : ∀ x ∈ O, J (wolffDevelopedProfileCovector h V (wolffDevelopedFastGraph h x)) =
      radialPFlux p (wolffDevelopedProfileCovector h V (wolffDevelopedFastGraph h x)))
    (hW : ContDiffOn ℝ 1 (wolffAdaptedBackgroundFlux p h γ' P a) O')
    {x : E} (hx : x ∈ O) :
    wolffAdaptedNormalization p h κ γ' (Φ x) *
      coordinateDivergence (wolffAdaptedBackgroundFlux p h γ' P a) (Φ x) =
    Real.exp ((p-1)*(x 0 - Φ x 0)/h) / (κ * (P (Φ x)).det) *
      jointProfileResidual p J (wolffDevelopedLogConductivity γ) wolffDevelopedProfileDirection V
        (h, wolffDevelopedFastGraph h x) := by
  have hΦAt (y : E) (hy : y ∈ O) : ContDiffAt ℝ 2 Φ y :=
    (hΦ y hy).contDiffAt (O.isOpen.mem_nhds hy)
  have hAread (y : E) (hy : y ∈ O) : a (Φ y) = Real.exp ((y 0 - Φ y 0) / h) •
      wolffDevelopedProfileCovector h V (wolffDevelopedFastGraph h y) := by
    have hNy : ∀ᶠ z in 𝓝 y, z ∈ O := O.isOpen.mem_nhds hy
    have hLocal : U ∘ Φ =ᶠ[𝓝 y] wolffDevelopedProfileFunction h V :=
      hNy.mono hUread
    exact wolffAdaptedBackgroundCovector_of_profile hh V hV (hU (Φ y) (hMap hy))
      ((hΦAt y hy).differentiableAt (by norm_num)) hLocal (hP hy) (ha y hy)
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ O := O.isOpen.mem_nhds hx
  have hWAt := ((hW (Φ x) (hMap hx)).contDiffAt (O'.isOpen.mem_nhds (hMap hx))).differentiableAt one_ne_zero
  exact wolffAdaptedBackgroundFlux_normalized_piola hp hh hκ Φ γ γ' P a
    (wolffDevelopedProfileCovector h V ∘ wolffDevelopedFastGraph h) J x (hΦAt x hx)
    (hNear.mono hP) (hNear.mono fun y hy => hdet y hy) (hNear.mono hγread) (hγpos x hx)
    (hNear.mono fun y hy => hAread y hy) (hNear.mono fun y hy => hRad y hy) hWAt _
    (wolffDevelopedProfile_divergence_eq_jointResidual p hh J hJ V hV γ x (hγ x hx) (hγpos x hx))

#print axioms wolffAdaptedBackgroundCovector_of_profile
#print axioms wolffAdaptedBackgroundFlux_eq_Pzero
end PLaplaceGenus.Wolff
