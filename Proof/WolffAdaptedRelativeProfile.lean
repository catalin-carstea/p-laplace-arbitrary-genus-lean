import Proof.WolffProductProfileFields
import Proof.WolffProfileJetFamilies
import Proof.WolffProfilePeriodicJets
import Proof.WolffJointTaylorExpansion

noncomputable section

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "X" => (P × ℝ)

private def polarAmplitude {p : ℝ} (hp : 1 < p) (b θ : P → ℝ) (x : X) : ℝ :=
  Real.exp (b x.1) * amplitude hp (x.2 + θ x.1)

/-- The approximate solution gradient after the adapted exponential
normalization. Its slow derivatives are taken at a frozen wavelength. -/
def adaptedRelativeProfileCovector {p : ℝ} (hp : 1 < p)
    (b θ : P → ℝ) (V : ℝ × X → ℝ) (Y : Fin 2 → P → P) (z : ℝ × X) : E :=
  (polarAmplitude hp b θ z.2)⁻¹ • profileJetCovector z.1
    (profileJetOf (profileProductDirections Y) (V.curry z.1) z.2)

theorem adaptedRelativeProfileCovector_zero {p : ℝ} (hp : 1 < p)
    (b θ : P → ℝ) (V : ℝ × X → ℝ) (Y : Fin 2 → P → P)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hV₀ : V.curry 0 = modulatedLeadingProfile hp b θ) (q : P) (s : ℝ) :
    adaptedRelativeProfileCovector hp b θ V Y (0,q,s) =
      (amplitude hp (s+θ q))⁻¹ • fastProfileVector hp (s+θ q) := by
  have hAmp : (Real.exp (b q) * amplitude hp (s+θ q))⁻¹ * Real.exp (b q) =
      (amplitude hp (s+θ q))⁻¹ := by
    field_simp [(Real.exp_pos _).ne', (amplitude_pos hp _).ne']
  have hlead :
      profileJetCovector 0 (profileJetOf (profileProductDirections Y)
          (modulatedLeadingProfile hp b θ) (q,s)) =
        Real.exp (b q) • fastProfileVector hp (s+θ q) := by
    ext i
    fin_cases i
    · change modulatedLeadingProfile hp b θ (q,s) + 0 * _ = Real.exp (b q) * profile hp (s+θ q)
      simp only [modulatedLeadingProfile, zero_mul, add_zero]
    · change profileDirection (profileProductDirections Y 2) (modulatedLeadingProfile hp b θ) (q,s)
        + 0 * _ = Real.exp (b q) * velocity hp (s+θ q)
      rw [zero_mul, add_zero, profileDirection_productFast_modulatedLeadingProfile hp Y hb hθ]
  change (polarAmplitude hp b θ (q,s))⁻¹ •
      profileJetCovector 0 (profileJetOf (profileProductDirections Y) (V.curry 0) (q,s)) = _
  rw [hV₀, hlead, smul_smul]
  exact congrArg (fun c : ℝ => c • fastProfileVector hp (s+θ q)) hAmp

theorem contDiff_adaptedRelativeProfileCovector {p : ℝ} (hp : 1 < p)
    (b θ : P → ℝ) (V : ℝ × X → ℝ) (Y : Fin 2 → P → P)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i)) :
    ContDiff ℝ (⊤ : ℕ∞) (adaptedRelativeProfileCovector hp b θ V Y) := by
  have hAmp : ContDiff ℝ (⊤ : ℕ∞) (polarAmplitude hp b θ : X → ℝ) :=
    (Real.contDiff_exp.comp (hb.comp contDiff_fst)).mul
      (((amplitude_smooth hp).of_le le_top).comp (contDiff_snd.add (hθ.comp contDiff_fst)))
  have hAmp₀ (x : X) : polarAmplitude hp b θ x ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (amplitude_pos hp _).ne'
  have hjet := contDiff_joint_profileJetOf (profileProductDirections Y)
    (profileProductDirections_smooth Y hY) V hV
  exact ((hAmp.inv hAmp₀).comp contDiff_snd).smul
    (contDiff_profileJetCovector.comp (contDiff_fst.prodMk hjet))

/-- The relative gradient is its polar unit vector plus a jointly
smooth multiple of the wavelength. -/
theorem exists_adaptedRelativeProfileCovector_difference {p : ℝ} (hp : 1 < p)
    (b θ : P → ℝ) (V : ℝ × X → ℝ) (Y : Fin 2 → P → P)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (hV₀ : V.curry 0 = modulatedLeadingProfile hp b θ) :
    ∃ A : ℝ × X → E, ContDiff ℝ (⊤ : ℕ∞) A ∧ ∀ h q s,
      adaptedRelativeProfileCovector hp b θ V Y (h,q,s) =
        (amplitude hp (s+θ q))⁻¹ • fastProfileVector hp (s+θ q) + h • A (h,q,s) := by
  let F := adaptedRelativeProfileCovector hp b θ V Y
  have hgrad : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_adaptedRelativeProfileCovector hp b θ V Y hb hθ hV hY
  have hk (i : Fin 2) : ∃ A : ℝ × X → ℝ, ContDiff ℝ (⊤ : ℕ∞) A ∧ ∀ h x,
      F (h,x) i = F (0,x) i + h * A (h,x) := by
    let f (z : ℝ × X) := F z i
    have hf : ContDiff ℝ (⊤ : ℕ∞) f := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hgrad
    obtain ⟨A,hA,he⟩ := exists_joint_wavelength_taylor_expansion f hf 0
    refine ⟨A,hA,fun h x => ?_⟩
    have ht := he h x
    simpa only [jointWavelengthTaylor, Finset.sum_range_one, iteratedDeriv_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, one_mul, div_one, Nat.zero_add, pow_one] using ht
  choose A hA heA using hk
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  let W (z : ℝ × X) := L (fun i => A i z)
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := L.contDiff.comp (contDiff_pi.2 hA)
  refine ⟨W,hW,fun h q s => ?_⟩
  have h0 : F (0,q,s) = _ := adaptedRelativeProfileCovector_zero hp b θ V Y hb hθ hV₀ q s
  change F (h,q,s) = _ + h • W (h,q,s)
  rw [← h0]
  ext i
  exact heA i h (q,s)

/-- The relative covector of the modulated profile is periodic in its
unevaluated fast argument. -/
theorem periodic_adaptedRelativeProfileCovector {p : ℝ} (hp : 1 < p)
    (b θ : P → ℝ) (V : ℝ × X → ℝ) (Y : Fin 2 → P → P)
    (hV : ∀ h q, Periodic (fun s => V (h,q,s)) (period p)) (h : ℝ) (q : P) :
    Periodic (fun s => adaptedRelativeProfileCovector hp b θ V Y (h,q,s)) (period p) := by
  intro s
  have hjet := profileJetOf_phase_periodic
    (profileProductDirections Y) (profileProductDirections_periodic Y (period p))
    (u := V.curry h) (hV h) q s
  have hshift : s + period p + θ q = s + θ q + period p := by ring
  simp only [adaptedRelativeProfileCovector, polarAmplitude, hjet, hshift, amplitude_periodic hp]


end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_adaptedRelativeProfileCovector_difference
