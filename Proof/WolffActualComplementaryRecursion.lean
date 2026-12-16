import Proof.WolffActualFirstCoefficient
import Proof.WolffComplementaryRecursion

open Filter Function
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- For every finite complementary correction, the normalized first
projected moments are the actual two slow transport expressions. -/
theorem complementaryProfileRecursion_first_transport {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (ℓ : P → Fin 2 → ℝ) (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ)
    (Y : Fin 2 → P → P) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (b θ : P → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hJnear : ∀ q s, J =ᶠ[𝓝 (Real.exp (b q) • fastProfileVector hp (s+θ q))] radialPFlux p)
    (N : ℕ) :
    let d := profileProductDirections Y
    let V := complementaryProfileRecursion hp J ℓ d b θ N
    ContDiff ℝ (⊤ : ℕ∞) V ∧
      (∀ h q, Periodic (fun s => V (h,q,s)) (period p)) ∧
      (fun x => V (0,x)) = modulatedLeadingProfile hp b θ ∧
      (∀ n, 0 < n → n ≤ N → ∃ a e : P → ℝ, ∀ q s,
        wavelengthCoefficient (jointProfileResidual p J ℓ d V) n (q,s) =
          a q * profile hp (s+θ q) + e q * velocity hp (s+θ q)) ∧
      ∀ q,
        let B (i : Fin 2) := fderiv ℝ b q (Y i q)
        let T (i : Fin 2) := fderiv ℝ θ q (Y i q)
        let Z := Real.pi * p * Real.exp (b q) ^ (p-1)
        let C (s : ℝ) := wavelengthCoefficient (jointProfileResidual p J ℓ d V) 1 (q,s)
        let m := shiftedProfileMoments hp (θ q) C
        m.1 / Z = B 0 - T 1 + modulationC p * ℓ q 0 ∧
          m.2 / Z = B 1 + T 0 + modulationS p * ℓ q 1 := by
  intro d
  have hphase : ∀ x, d 2 x = (0,1) := congrFun (profileProductDirections_fast Y)
  intro V
  obtain ⟨hV,hper,hV₀,hspan,hm⟩ := complementaryProfileRecursion_specification hp J hJ ℓ hℓ d
    (profileProductDirections_smooth Y hY) hphase
    (profileProductDirections_periodic Y (period p)) b θ hb hθ hJnear N
  refine ⟨hV,hper,hV₀,hspan,fun q => ?_⟩
  let B (i : Fin 2) := fderiv ℝ b q (Y i q)
  let T (i : Fin 2) := fderiv ℝ θ q (Y i q)
  let Z := Real.pi * p * Real.exp (b q) ^ (p-1)
  let C (s : ℝ) := wavelengthCoefficient (jointProfileResidual p J ℓ d V) 1 (q,s)
  let C₀ (s : ℝ) := wavelengthCoefficient
    (jointProfileResidual p J ℓ d (fun z => modulatedLeadingProfile hp b θ z.2)) 1 (q,s)
  change (shiftedProfileMoments hp (θ q) C).1 / Z = _ ∧
    (shiftedProfileMoments hp (θ q) C).2 / Z = _
  have hm_q := hm q
  change shiftedProfileMoments hp (θ q) C = shiftedProfileMoments hp (θ q) C₀ at hm_q
  rw [hm_q]
  have he : C₀ = fun s => Real.exp (b q) ^ (p-1) *
      firstSource hp (B 0) (B 1) (T 0) (T 1) (ℓ q 0) (ℓ q 1) (s+θ q) :=
    funext fun s => wavelengthCoefficient_modulatedLeadingProfile_one hp J
      (hJ.of_le (WithTop.coe_le_coe.mpr le_top)) ℓ Y hY hb hθ q s (hJnear q)
  rw [he]
  exact normalized_shifted_firstSource_moments hp (Real.exp (b q)) (θ q)
    (B 0) (B 1) (T 0) (T 1) (ℓ q 0) (ℓ q 1) (Real.exp_pos _)

/-- For every finite complementary correction, the normalized first
projected moments are the actual two slow transport expressions. -/
theorem exists_complementary_profile_with_first_transport {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (ℓ : P → Fin 2 → ℝ) (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ)
    (Y : Fin 2 → P → P) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (b θ : P → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hJnear : ∀ q s, J =ᶠ[𝓝 (Real.exp (b q) • fastProfileVector hp (s+θ q))] radialPFlux p)
    (N : ℕ) :
    let d := profileProductDirections Y
    ∃ V : ℝ × (P × ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) V ∧
      (∀ h q, Periodic (fun s => V (h,q,s)) (period p)) ∧
      (fun x => V (0,x)) = modulatedLeadingProfile hp b θ ∧
      (∀ n, 0 < n → n ≤ N → ∃ a e : P → ℝ, ∀ q s,
        wavelengthCoefficient (jointProfileResidual p J ℓ d V) n (q,s) =
          a q * profile hp (s+θ q) + e q * velocity hp (s+θ q)) ∧
      ∀ q,
        let B (i : Fin 2) := fderiv ℝ b q (Y i q)
        let T (i : Fin 2) := fderiv ℝ θ q (Y i q)
        let Z := Real.pi * p * Real.exp (b q) ^ (p-1)
        let C (s : ℝ) := wavelengthCoefficient (jointProfileResidual p J ℓ d V) 1 (q,s)
        let m := shiftedProfileMoments hp (θ q) C
        m.1 / Z = B 0 - T 1 + modulationC p * ℓ q 0 ∧
          m.2 / Z = B 1 + T 0 + modulationS p * ℓ q 1 := by
  intro d
  exact ⟨complementaryProfileRecursion hp J ℓ d b θ N,
    complementaryProfileRecursion_first_transport hp J hJ ℓ hℓ Y hY b θ hb hθ hJnear N⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_complementary_profile_with_first_transport

#print axioms PLaplaceGenus.Wolff.complementaryProfileRecursion_first_transport
