import WolffAdaptedPzero
import WolffDevelopedAdaptedMap

noncomputable section

open Function Filter MeasureTheory Set Matrix TopologicalSpace
open scoped ContDiff Topology Matrix Gradient

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The physical forcing read on one adapted chart, with Ψ the branch of
the inverse map to the developed chart. -/
def wolffAdaptedPzeroRead (p h κ : ℝ) (J : E → E) (V : ℝ × (E × ℝ) → ℝ)
    (γ : E → ℝ) (Ψ : E → E) (P : E → Mat₂) (X : E) : ℝ :=
  Real.exp ((p-1)*((Ψ X) 0 - X 0)/h) / (κ * (P X).det) *
    jointProfileResidual p J (wolffDevelopedLogConductivity γ) wolffDevelopedProfileDirection V
      (h, wolffDevelopedFastGraph h (Ψ X))

/-- Read the actual manuscript forcing through the inverse of each
selected adapted chart branch. The original developed profile and γ are
unchanged. -/
theorem wolffAdaptedPzeroRead_eqOn_background
    {p h κ : ℝ} (hp : 1 < p) (hh : 0 < h) (hκ : 0 < κ)
    (J : E → E) (hJ : ContDiff ℝ ∞ J) (V : ℝ × (E × ℝ) → ℝ) (hV : ContDiff ℝ ∞ V)
    {O O' : Opens E} (b θ : E → ℝ) (hb : ContDiff ℝ ∞ b) (hθ : ContDiff ℝ ∞ θ)
    (Ψ : E → E)
    (hMap : MapsTo (wolffDevelopedAdaptedMap hp h b θ) O O')
    (hInvMap : MapsTo Ψ O' O) (hInv : RightInvOn Ψ (wolffDevelopedAdaptedMap hp h b θ) O')
    (U : E → ℝ) (hU : ∀ y ∈ O', DifferentiableAt ℝ U y)
    (hUread : EqOn (U ∘ wolffDevelopedAdaptedMap hp h b θ) (wolffDevelopedProfileFunction h V) O)
    (γ γ' : E → ℝ) (hγ : ∀ x ∈ O, DifferentiableAt ℝ γ x) (hγpos : ∀ x ∈ O, 0 < γ x)
    (hγread : EqOn (γ' ∘ wolffDevelopedAdaptedMap hp h b θ) γ O)
    (P : E → Mat₂) (hP : EqOn (P ∘ wolffDevelopedAdaptedMap hp h b θ)
      (fun y => euclideanJacobian (fderiv ℝ (wolffDevelopedAdaptedMap hp h b θ) y)) O)
    (hdet : ∀ X ∈ O', 0 < (P X).det)
    (a : E → E)
    (ha : ∀ X ∈ O', a X = (h * Real.exp (-(X 0 / h))) •
      WithLp.toLp 2 ((P X)ᵀ *ᵥ WithLp.ofLp (gradient U X)))
    (hRad : ∀ x ∈ O, J (wolffDevelopedProfileCovector h V (wolffDevelopedFastGraph h x)) =
      radialPFlux p (wolffDevelopedProfileCovector h V (wolffDevelopedFastGraph h x)))
    (hW : ContDiffOn ℝ 1 (wolffAdaptedBackgroundFlux p h γ' P a) O') :
    EqOn (wolffAdaptedPzeroRead p h κ J V γ Ψ P)
      (fun X => wolffAdaptedNormalization p h κ γ' X *
        coordinateDivergence (wolffAdaptedBackgroundFlux p h γ' P a) X) O' := by
  intro X hX
  let Φ := wolffDevelopedAdaptedMap hp h b θ
  have hΦ : ContDiffOn ℝ 2 Φ O :=
    ((contDiff_wolffDevelopedAdaptedMap hp h b θ hb hθ).of_le (by simp)).contDiffOn
  have he := wolffAdaptedBackgroundFlux_eq_Pzero hp hh hκ J hJ V hV Φ hΦ hMap U hU hUread
    γ γ' hγ hγpos hγread P hP (fun y hy => hdet (Φ y) (hMap hy)) a
    (fun y hy => ha (Φ y) (hMap hy)) hRad hW (hInvMap hX)
  have hXread : Φ (Ψ X) = X := hInv hX
  rw [hXread] at he
  exact he.symm

/-- Transfer the chart read of the given physical L² forcing value to
the exact background input of the weak correction equation. -/
theorem ae_background_from_wolffAdaptedPzeroRead
    {O : Opens E} {f : E → ℝ} {p h κ : ℝ}
    (J : E → E) (V : ℝ × (E × ℝ) → ℝ)
    (γ γ' : E → ℝ) (Ψ : E → E) (P : E → Mat₂) (a : E → E)
    (hRead : EqOn (wolffAdaptedPzeroRead p h κ J V γ Ψ P)
      (fun X => wolffAdaptedNormalization p h κ γ' X *
        coordinateDivergence (wolffAdaptedBackgroundFlux p h γ' P a) X) O)
    (hValue : f =ᵐ[MeasureTheory.volume.restrict O] wolffAdaptedPzeroRead p h κ J V γ Ψ P) :
    f =ᵐ[MeasureTheory.volume.restrict O] fun X => wolffAdaptedNormalization p h κ γ' X *
      coordinateDivergence (wolffAdaptedBackgroundFlux p h γ' P a) X := by
  filter_upwards [hValue, MeasureTheory.ae_restrict_mem O.isOpen.measurableSet] with X hX hmem
  exact hX.trans (hRead hmem)

#print axioms wolffAdaptedPzeroRead_eqOn_background
#print axioms ae_background_from_wolffAdaptedPzeroRead
end PLaplaceGenus.Wolff
