import Proof.WolffActualComplementaryRecursion
import Proof.WolffProjectedMomentExpansion

open Filter Function
open scoped ContDiff Topology Interval

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The two normalized projections of the corrected profile use the
profile and velocity test functions in that order. -/
noncomputable def normalizedCellMoment {p : ℝ} (hp : 1 < p)
    (b θ : ℝ) (F : ℝ → ℝ) (i : Fin 2) : ℝ :=
  let u := if i = 0 then profile hp else velocity hp
  shiftedCellPair hp θ F (fun s => u (s+θ)) / (Real.pi * p * Real.exp b ^ (p-1))

/-- The zero and first wavelength coefficients of the actual projected
residual. The first coefficients are expressed in the slow coframe. -/
theorem complementaryProfile_moment_zero_and_deriv {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (ℓ : P → Fin 2 → ℝ) (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ)
    (Y : Fin 2 → P → P) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (b θ : P → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hnear : ∀ q s, J =ᶠ[𝓝 (Real.exp (b q) • fastProfileVector hp (s+θ q))] radialPFlux p)
    (n : ℕ) (q : P) :
    let d := profileProductDirections Y
    let V := complementaryProfileRecursion hp J ℓ d b θ n
    let F := jointProfileResidual p J ℓ d V
    let M (h : ℝ) (i : Fin 2) := normalizedCellMoment hp (b q) (θ q) (fun s => F (h,q,s)) i
    let B (i : Fin 2) := fderiv ℝ b q (Y i q)
    let T (i : Fin 2) := fderiv ℝ θ q (Y i q)
    (∀ i, M 0 i = 0) ∧
      HasDerivAt (fun h => M h 0) (B 0 - T 1 + modulationC p * ℓ q 0) 0 ∧
      HasDerivAt (fun h => M h 1) (B 1 + T 0 + modulationS p * ℓ q 1) 0 := by
  intro d V F M B T
  obtain ⟨hV,_,hV₀,_,hm⟩ :=
    complementaryProfileRecursion_first_transport hp J hJ ℓ hℓ Y hY b θ hb hθ hnear n
  have hD := profileProductDirections_smooth Y hY
  have hphase := congrFun (profileProductDirections_fast Y)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_jointProfileResidual p J hJ ℓ hℓ d hD V hV
  have hzero (x : P × ℝ) : F (0,x) = 0 := by
    obtain ⟨y,s⟩ := x
    have he := wavelengthCoefficient_zero_of_leading hp J (hJ.differentiable (by simp))
      ℓ d hphase hb hθ V hV₀ y s (hnear y)
    simpa only [wavelengthCoefficient, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      using he
  refine ⟨?_,?_,?_⟩
  · intro i
    simp only [M, normalizedCellMoment, hzero, shiftedCellPair, mul_zero, zero_mul,
      intervalIntegral.integral_zero, zero_div]
  · have hh := hasDerivAt_normalizedShiftedCellMoment_zero hp b θ F (profile hp)
      hb hθ hF ((profile_smooth hp).of_le le_top) hzero q
    have hmq : (shiftedCellPair hp (θ q) (fun s => wavelengthCoefficient F 1 (q,s))
        (fun s => profile hp (s+θ q))) / (Real.pi * p * Real.exp (b q) ^ (p-1)) =
        B 0 - T 1 + modulationC p * ℓ q 0 := (hm q).1
    dsimp only at hh
    rw [hmq] at hh
    exact hh
  · have hh := hasDerivAt_normalizedShiftedCellMoment_zero hp b θ F (velocity hp)
      hb hθ hF ((velocity_smooth hp).of_le le_top) hzero q
    have hmq : (shiftedCellPair hp (θ q) (fun s => wavelengthCoefficient F 1 (q,s))
        (fun s => velocity hp (s+θ q))) / (Real.pi * p * Real.exp (b q) ^ (p-1)) =
        B 1 + T 0 + modulationS p * ℓ q 1 := (hm q).2
    dsimp only at hh
    rw [hmq] at hh
    exact hh

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.complementaryProfile_moment_zero_and_deriv
