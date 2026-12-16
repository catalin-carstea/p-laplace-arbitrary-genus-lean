import Proof.WolffFirstResidualCoefficient
import Proof.WolffFirstModulation
import Proof.WolffFastResidualBase
import Proof.WolffScaledCellCorrector
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.LinearCombination

open Filter Function
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Linearized flux components along a positively dilated profile. -/
theorem scaledProfileFluxDerivative_components {p : ℝ} (hp : 1 < p)
    (J : E → E) (A : ℝ) (hA : 0 < A) (s : ℝ)
    (hnear : J =ᶠ[𝓝 (A • fastProfileVector hp s)] radialPFlux p)
    (w : E) :
    (fderiv ℝ J (A • fastProfileVector hp s) (A • w)) 0 =
      A ^ (p-1) * (B11 hp s * w 0 + B12 hp s * w 1) ∧
    (fderiv ℝ J (A • fastProfileVector hp s) (A • w)) 1 =
      A ^ (p-1) * (B12 hp s * w 0 + B22 hp s * w 1) := by
  have hn : fastProfileVector hp s ≠ 0 :=
    norm_pos_iff.mp (by rw [norm_fastProfileVector]; exact amplitude_pos hp s)
  have he := fderiv_radialPFlux_fastProfileVector hp s w
  have hpow : A ^ (p-2) * A = A ^ (p-1) := by
    calc
      _ = A ^ (p-2) * A ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = A ^ (p - 2 + 1) := (Real.rpow_add hA _ _).symm
      _ = A ^ (p - 1) := by congr 1; ring
  rw [hnear.fderiv_eq, fderiv_radialPFlux_smul p hA hn, map_smul, smul_smul, hpow]
  constructor
  · change A ^ (p-1) * (fderiv ℝ (radialPFlux p) (fastProfileVector hp s) w) 0 = _
    rw [he.1]
  · change A ^ (p-1) * (fderiv ℝ (radialPFlux p) (fastProfileVector hp s) w) 1 = _
    rw [he.2]

noncomputable def profileParameterVariation {p : ℝ} (hp : 1 < p)
    (b θ : ℝ) (s : ℝ) : ℝ :=
  b * profile hp s + θ * velocity hp s

/-- The two slow derivatives of the leading flux obtained by varying its
amplitude and translating its phase. The input vector is the derivative
of the leading covector with respect to those two parameters. -/
theorem scaledProfileFluxDerivative_parameterVariation {p : ℝ} (hp : 1 < p)
    (J : E → E) (A : ℝ) (hA : 0 < A) (b θ s : ℝ)
    (hnear : J =ᶠ[𝓝 (A • fastProfileVector hp s)] radialPFlux p) :
    let w : E := WithLp.toLp 2 ![profileParameterVariation hp b θ s,
      b * velocity hp s + θ * acceleration hp s]
    (fderiv ℝ J (A • fastProfileVector hp s) (A • w)) 0 =
      A ^ (p-1) * ((p-1) * b * profileCurrent1 hp s + θ * deriv (profileCurrent1 hp) s) ∧
    (fderiv ℝ J (A • fastProfileVector hp s) (A • w)) 1 =
      A ^ (p-1) * ((p-1) * b * profileCurrent2 hp s + θ * deriv (profileCurrent2 hp) s) := by
  let w : E := WithLp.toLp 2 ![profileParameterVariation hp b θ s,
    b * velocity hp s + θ * acceleration hp s]
  obtain ⟨h₀,h₁⟩ := scaledProfileFluxDerivative_components hp J A hA s hnear w
  obtain ⟨hE₀,hE₁,hD₀,hD₁⟩ := profile_current_identities hp s
  constructor
  · rw [h₀]
    congr 1
    change B11 hp s * (b * profile hp s + θ * velocity hp s) +
      B12 hp s * (b * velocity hp s + θ * acceleration hp s) = _
    linear_combination -b * hE₀ - θ * hD₀
  · rw [h₁]
    congr 1
    change B12 hp s * (b * profile hp s + θ * velocity hp s) +
      B22 hp s * (b * velocity hp s + θ * acceleration hp s) = _
    linear_combination -b * hE₁ - θ * hD₁

private theorem scaledProfileFlux_value {p : ℝ} (hp : 1 < p) (J : E → E)
    (A : ℝ) (hA : 0 < A) (s : ℝ)
    (hnear : J =ᶠ[𝓝 (A • fastProfileVector hp s)] radialPFlux p) :
    J (A • fastProfileVector hp s) 0 = A ^ (p-1) * profileCurrent1 hp s ∧
    J (A • fastProfileVector hp s) 1 = A ^ (p-1) * profileCurrent2 hp s := by
  rw [hnear.eq_of_nhds, radialPFlux, norm_smul, Real.norm_of_nonneg hA.le,
    norm_fastProfileVector, Real.mul_rpow hA.le (amplitude_pos hp s).le, smul_smul]
  have he : A ^ (p-2) * amplitude hp s ^ (p-2) * A =
      A ^ (p-1) * amplitude hp s ^ (p-2) := by
    have hpow : A ^ (p-2) * A = A ^ (p-1) := by
      calc
        _ = A ^ (p-2) * A ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = A ^ (p - 2 + 1) := (Real.rpow_add hA _ _).symm
        _ = A ^ (p - 1) := by congr 1; ring
    rw [mul_right_comm, hpow]
  rw [he]
  constructor
  · change (A ^ (p-1) * amplitude hp s ^ (p-2)) * profile hp s = _
    unfold profileCurrent1
    ring
  · change (A ^ (p-1) * amplitude hp s ^ (p-2)) * velocity hp s = _
    unfold profileCurrent2
    ring

/-- The first wavelength derivative of the actual residual, expressed
in the manuscript's six amplitude, phase and log-weight readings. -/
theorem hasDerivAt_profileResidualJet_firstSource {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : ContDiff ℝ 2 J) (ℓ : Fin 2 → ℝ) (v : ProfileJet)
    (A θ bX bY θX θY s : ℝ) (hA : 0 < A)
    (hnear : ∀ t, J =ᶠ[𝓝 (A • fastProfileVector hp (t+θ))] radialPFlux p) :
    let a (t : ℝ) := A • fastProfileVector hp (t+θ)
    let X := profileParameterVariation hp bX θX
    let Y := profileParameterVariation hp bY θY
    let w (t : ℝ) : E := A • WithLp.toLp 2 ![X (t+θ),Y (t+θ)]
    DifferentiableAt ℝ a s → DifferentiableAt ℝ w s →
    profileJetCovector 0 v = a s → profileJetCovectorDeriv 0 v 2 = deriv a s →
    profileJetCovector 1 v - profileJetCovector 0 v = w s →
    profileJetCovectorDeriv 1 v 2 - profileJetCovectorDeriv 0 v 2 = deriv w s →
    profileJetCovectorDeriv 0 v 0 = A • WithLp.toLp 2 ![X (s+θ),
      bX * velocity hp (s+θ) + θX * acceleration hp (s+θ)] →
    profileJetCovectorDeriv 0 v 1 = A • WithLp.toLp 2 ![Y (s+θ),
      bY * velocity hp (s+θ) + θY * acceleration hp (s+θ)] →
    HasDerivAt (fun h => profileResidualJet p J ℓ h v)
      (A ^ (p-1) * firstSource hp bX bY θX θY (ℓ 0) (ℓ 1) (s+θ)) 0 := by
  intro a X Y w ha hw ha₀ ha₁ hw₀ hw₁ hX hY
  let U (t : ℝ) := B12 hp t * X t
  let V (t : ℝ) := B22 hp t * Y t
  let Z (t : ℝ) := fderiv ℝ J (a t) (w t)
  have hZ (t : ℝ) : Z t 0 = A ^ (p-1) * (B11 hp (t+θ) * X (t+θ) + B12 hp (t+θ) * Y (t+θ)) ∧
      Z t 1 = A ^ (p-1) * (U (t+θ) + V (t+θ)) :=
    scaledProfileFluxDerivative_components hp J A hA (t+θ) (hnear t) (WithLp.toLp 2 ![X (t+θ),Y (t+θ)])
  have hU : Differentiable ℝ U := ((B12_smooth hp).differentiable (by simp)).mul
    (((profile_smooth hp).differentiable (by simp)).const_mul bX |>.add
      (((velocity_smooth hp).differentiable (by simp)).const_mul θX))
  have hV : Differentiable ℝ V := ((B22_smooth hp).differentiable (by simp)).mul
    (((profile_smooth hp).differentiable (by simp)).const_mul bY |>.add
      (((velocity_smooth hp).differentiable (by simp)).const_mul θY))
  have hZdiff : DifferentiableAt ℝ Z s :=
    (((hJ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt.comp s ha).clm_apply hw
  have hZderiv := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s
    hZdiff.hasDerivAt).deriv
  change deriv (fun t => Z t 1) s = deriv Z s 1 at hZderiv
  rw [funext (fun t => (hZ t).2), deriv_const_mul_field] at hZderiv
  rw [show (fun t => U (t+θ) + V (t+θ)) = (fun t => (U+V) (t+θ)) from rfl,
    deriv_comp_add_const, deriv_add (hU _) (hV _)] at hZderiv
  have h := hasDerivAt_profileResidualJet_firstWavelength p J hJ ℓ v ha hw ha₀ ha₁ hw₀ hw₁
  change HasDerivAt _ ((p-1) * Z s 0 + deriv Z s 1 + _ + _ + _ + _) 0 at h
  have htermX := (scaledProfileFluxDerivative_parameterVariation hp J A hA bX θX (s+θ) (hnear s)).1
  have htermY := (scaledProfileFluxDerivative_parameterVariation hp J A hA bY θY (s+θ) (hnear s)).2
  obtain ⟨hJ₀,hJ₁⟩ := scaledProfileFlux_value hp J A hA (s+θ) (hnear s)
  rw [(hZ s).1, ← hZderiv, hX, hY, htermX, htermY, hJ₀, hJ₁] at h
  have hsrcX := (first_source_profile_decomposition hp bX θX (ℓ 0) (s+θ)).1
  have hsrcY := (first_source_profile_decomposition hp bY θY (ℓ 1) (s+θ)).2
  convert h using 1
  unfold firstSource
  dsimp only [U,V,X,Y,profileParameterVariation]
  linear_combination - (A ^ (p-1)) * hsrcX - (A ^ (p-1)) * hsrcY

/-- The normalized shifted moments are the affine transport pair. -/
theorem normalized_shifted_firstSource_moments {p : ℝ} (hp : 1 < p)
    (A θ bX bY θX θY lX lY : ℝ) (hA : 0 < A) :
    let S (s : ℝ) := A ^ (p-1) * firstSource hp bX bY θX θY lX lY (s+θ)
    let w (s : ℝ) := profile hp (s+θ)
    let v (s : ℝ) := velocity hp (s+θ)
    shiftedCellPair hp θ S w / (Real.pi * p * A ^ (p-1)) =
      bX - θY + modulationC p * lX ∧
    shiftedCellPair hp θ S v / (Real.pi * p * A ^ (p-1)) =
      bY + θX + modulationS p * lY := by
  let F := firstSource hp bX bY θX θY lX lY
  have hp₀ : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
  have hp₁ : p-1 ≠ 0 := by linarith
  have hA₀ : A ^ (p-1) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  have hF := firstSource_periodic hp bX bY θX θY lX lY
  obtain ⟨hw,hv⟩ := firstSource_moments hp bX bY θX θY lX lY
  constructor
  · change shiftedCellPair hp θ (fun s => A ^ (p-1) * F (s+θ))
      (fun s => profile hp (s+θ)) / _ = _
    rw [shiftedCellPair_const_mul_left, shiftedCellPair_translate hp θ F _ hF (profile_periodic hp),
      cellPair_symm hp F (profile hp), hw]
    unfold modulationC
    field_simp [hA₀, Real.pi_ne_zero, hp₀, hp₁]
  · change shiftedCellPair hp θ (fun s => A ^ (p-1) * F (s+θ))
      (fun s => velocity hp (s+θ)) / _ = _
    rw [shiftedCellPair_const_mul_left, shiftedCellPair_translate hp θ F _ hF (velocity_periodic hp),
      cellPair_symm hp F (velocity hp), hv]
    unfold modulationS
    field_simp [hA₀, Real.pi_ne_zero, hp₀, hp₁]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.scaledProfileFluxDerivative_parameterVariation
#print axioms PLaplaceGenus.Wolff.hasDerivAt_profileResidualJet_firstSource
#print axioms PLaplaceGenus.Wolff.normalized_shifted_firstSource_moments
