import Proof.WolffModulatedPrincipalExpansion
import Proof.WolffActualAdaptedInverseJets
import Proof.WolffAdaptedPrincipalJetBounds

noncomputable section

open Function Matrix Set
open scoped ContDiff Matrix

namespace PLaplaceGenus.Wolff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)

/-- The actual principal coefficient in the chart obtained by applying
the modulated adaptation to developed Euclidean coordinates. -/
def modulatedPrincipalCoefficient {p : ℝ} (hp : 1 < p)
    (b θ : Plane → ℝ) (V : ℝ × (Plane × ℝ) → ℝ) (X : Fin 2 → Plane → Plane)
    (h : ℝ) (β : Plane → Plane) (x : Plane) : Mat₂ :=
  let z := (h, fastPhaseGraph Y h (β x))
  let Q := modulatedAdaptedJointJacobian hp θ (slowModulationJacobian b θ) z
  let a := adaptedRelativeProfileCovector hp b θ V X z
  let A := euclideanJacobian (fderiv ℝ (radialPFlux p) a)
  (Real.sqrt (p-1) * Q.det)⁻¹ • (Q * A * Qᵀ)

/-- The actual principal error and both of its scaled derivatives are
uniformly of first order in the wavelength in the adapted chart. -/
theorem exists_modulatedPrincipal_scaledJetBound {p : ℝ} (hp : 1 < p)
    (b θ : Plane → ℝ) (V : ℝ × (Plane × ℝ) → ℝ) (X : Fin 2 → Plane → Plane)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hX : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (X i))
    (hV₀ : V.curry 0 = modulatedLeadingProfile hp b θ)
    (hVper : ∀ h q, Periodic (fun s => V (h,q,s)) (period p))
    {K : Set Plane} (hK : IsCompact K)
    (β : ℝ → Plane → Plane) (S : ℝ → Set Plane)
    {ε A : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA : 1 ≤ A)
    (hS : ∀ h ∈ Ioc (0 : ℝ) ε, IsOpen (S h))
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ContDiffOn ℝ 3 (β h) (S h) ∧
      MapsTo (β h) (S h) K ∧ ∀ x ∈ S h,
        ‖iteratedFDeriv ℝ 1 (β h) x‖ ≤ A ∧ h * ‖iteratedFDeriv ℝ 2 (β h) x‖ ≤ A) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ h ∈ Ioc (0 : ℝ) η, ∀ i j x, x ∈ S h → ∀ n ≤ 2,
        h^n * ‖iteratedFDeriv ℝ n (fun y =>
          modulatedPrincipalCoefficient hp b θ V X h (β h) y i j - (1 : Mat₂) i j) x‖ ≤ C*h := by
  let D := slowModulationJacobian b θ
  obtain ⟨ζ,hζ,c,hc,hper,hread⟩ := exists_modulatedPrincipal_expansion hp b θ V X D
    hb hθ hV hX (contDiff_slowModulationJacobian b θ hb hθ) hV₀ hVper hK
  let η := min ε ζ
  have hη : 0 < η := lt_min hε hζ
  have hηε : η ≤ ε := min_le_left _ _
  have hηζ : η ≤ ζ := min_le_right _ _
  have hdom (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) η) : h ∈ Ioc (0 : ℝ) ε := ⟨hh.1,hh.2.trans hηε⟩
  let c' (ij : Fin 2 × Fin 2) (z : ℝ × (Plane × ℝ)) := c z ij.1 ij.2
  let B (h : ℝ) (ij : Fin 2 × Fin 2) (x : Plane) :=
    modulatedPrincipalCoefficient hp b θ V X h (β h) x ij.1 ij.2
  have hs (h : ℝ) (q : Plane) : fastPhaseGraph Y h q = (q,q 1/h) := by
    change (q,h⁻¹ * q 1) = _
    rw [div_eq_mul_inv, mul_comm (q 1)]
  obtain ⟨C,hC,hcBound⟩ := exists_adaptedPrincipalError_scaledJetBound c'
    (fun ij => hc ij.1 ij.2) (fun _ => Y) hK (period_pos hp)
    (fun ij h q s => congrArg (fun M : Mat₂ => M ij.1 ij.2) (hper h q s))
    β S (hηε.trans hε₁) (fun h hh => hS h (hdom h hh)) hA
    (fun h hh => hβ h (hdom h hh)) B (fun ij => (1 : Mat₂) ij.1 ij.2) (by
      intro h hh ij x hx
      obtain ⟨_,_,_,he⟩ := hread h ⟨hh.1,hh.2.trans hηζ⟩ (β h x)
        ((hβ h (hdom h hh)).2.1 hx) ((β h x) 1/h)
      have he' := congrArg (fun M : Mat₂ => M ij.1 ij.2) he
      simpa only [B,c',modulatedPrincipalCoefficient,hs,D,Matrix.sub_apply,Matrix.smul_apply,
        smul_eq_mul] using he')
  exact ⟨η,hη,hηε,C,hC,fun h hh i j x hx n hn => hcBound h hh (i,j) x hx n hn⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_modulatedPrincipal_scaledJetBound
