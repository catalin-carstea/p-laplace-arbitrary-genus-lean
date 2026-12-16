import Proof.WolffProfileResidualJet
import Proof.WolffFastLinearization

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem covector_affine (v : ProfileJet) (h : ℝ) :
    profileJetCovector h v = profileJetCovector 0 v +
      h • (profileJetCovector 1 v - profileJetCovector 0 v) := by
  ext i
  fin_cases i
  · change v.1 + h * v.2.1 0 = v.1 + 0 * v.2.1 0 +
      h * ((v.1 + 1 * v.2.1 0) - (v.1 + 0 * v.2.1 0))
    ring
  · change v.2.1 2 + h * v.2.1 1 = v.2.1 2 + 0 * v.2.1 1 +
      h * ((v.2.1 2 + 1 * v.2.1 1) - (v.2.1 2 + 0 * v.2.1 1))
    ring

private theorem covectorDeriv_affine (v : ProfileJet) (i : Fin 3) (h : ℝ) :
    profileJetCovectorDeriv h v i = profileJetCovectorDeriv 0 v i +
      h • (profileJetCovectorDeriv 1 v i - profileJetCovectorDeriv 0 v i) := by
  ext k
  fin_cases k
  · change v.2.1 i + h * v.2.2 i 0 = v.2.1 i + 0 * v.2.2 i 0 +
      h * ((v.2.1 i + 1 * v.2.2 i 0) - (v.2.1 i + 0 * v.2.2 i 0))
    ring
  · change v.2.2 i 2 + h * v.2.2 i 1 = v.2.2 i 2 + 0 * v.2.2 i 1 +
      h * ((v.2.2 i 2 + 1 * v.2.2 i 1) - (v.2.2 i 2 + 0 * v.2.2 i 1))
    ring

/-- The first coefficient for a wavelength-independent profile is the
fast divergence of the linearized slow-flux variation plus the slow
divergence and weight term of the leading flux. -/
theorem hasDerivAt_profileResidualJet_firstWavelength (p : ℝ)
    (J : E → E) (hJ : ContDiff ℝ 2 J) (ℓ : Fin 2 → ℝ) (v : ProfileJet)
    {a w : ℝ → E} {s : ℝ}
    (ha : DifferentiableAt ℝ a s) (hw : DifferentiableAt ℝ w s)
    (ha₀ : profileJetCovector 0 v = a s)
    (ha₁ : profileJetCovectorDeriv 0 v 2 = deriv a s)
    (hw₀ : profileJetCovector 1 v - profileJetCovector 0 v = w s)
    (hw₁ : profileJetCovectorDeriv 1 v 2 - profileJetCovectorDeriv 0 v 2 = deriv w s) :
    HasDerivAt (fun h => profileResidualJet p J ℓ h v)
      ((p - 1) * (fderiv ℝ J (a s) (w s)) 0 +
        (deriv (fun t => fderiv ℝ J (a t) (w t)) s) 1 +
        (fderiv ℝ J (a s) (profileJetCovectorDeriv 0 v 0)) 0 +
        (fderiv ℝ J (a s) (profileJetCovectorDeriv 0 v 1)) 1 +
        ℓ 0 * J (a s) 0 + ℓ 1 * J (a s) 1) 0 := by
  let z (h : ℝ) := profileJetCovector h v
  let dz (i : Fin 3) (h : ℝ) := profileJetCovectorDeriv h v i
  let S (h : ℝ) := (fderiv ℝ J (z h) (dz 0 h)) 0 +
    (fderiv ℝ J (z h) (dz 1 h)) 1 + ℓ 0 * J (z h) 0 + ℓ 1 * J (z h) 1
  have hId : Differentiable ℝ (fun h : ℝ => h) := differentiable_id
  have hz : Differentiable ℝ z := by
    change Differentiable ℝ (profileJetCovector · v)
    rw [funext (covector_affine v)]
    exact (differentiable_const _).add (hId.smul_const _)
  have hdz (i : Fin 3) : Differentiable ℝ (dz i) := by
    change Differentiable ℝ (fun h => profileJetCovectorDeriv h v i)
    rw [funext (covectorDeriv_affine v i)]
    exact (differentiable_const _).add (hId.smul_const _)
  have hDJ := ((hJ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).comp hz
  have hF (i j : Fin 2) :
      Differentiable ℝ (fun h => (fderiv ℝ J (z h) (dz (Fin.castSucc i) h)) j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiable.comp
      (hDJ.clm_apply (hdz (Fin.castSucc i)))
  have hG (i : Fin 2) : Differentiable ℝ (fun h => J (z h) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp ((hJ.differentiable (by norm_num)).comp hz)
  have hS : Differentiable ℝ S :=
    (((hF 0 0).add (hF 1 1)).add ((hG 0).const_mul _)).add ((hG 1).const_mul _)
  have hslow : HasDerivAt (fun h : ℝ => h * S h) (S 0) 0 := by
    have hd := (hasDerivAt_id (0 : ℝ)).mul (hS 0).hasDerivAt
    change HasDerivAt (fun h : ℝ => h * S h) (1 * S 0 + 0 * deriv S 0) 0 at hd
    simpa only [one_mul, zero_mul, add_zero] using hd
  have hfast := hasDerivAt_fastProfileFluxResidual_perturbation p J hJ ha.hasDerivAt hw.hasDerivAt
  have h := hfast.add hslow
  have he (h : ℝ) : profileResidualJet p J ℓ h v =
      fastProfileFluxResidual p J (a s + h • w s) (deriv a s + h • deriv w s) + h * S h := by
    unfold profileResidualJet fastProfileFluxResidual
    rw [show a s + h • w s = z h by
      change _ = profileJetCovector h v
      rw [covector_affine v h, hw₀, ha₀],
      show deriv a s + h • deriv w s = dz 2 h by
        change _ = profileJetCovectorDeriv h v 2
        rw [covectorDeriv_affine v 2 h, hw₁, ha₁]]
  have hS₀ : S 0 = (fderiv ℝ J (a s) (profileJetCovectorDeriv 0 v 0)) 0 +
      (fderiv ℝ J (a s) (profileJetCovectorDeriv 0 v 1)) 1 +
      ℓ 0 * J (a s) 0 + ℓ 1 * J (a s) 1 := by
    dsimp only [S, z, dz]
    rw [ha₀]
  have hd : ((p - 1) * (fderiv ℝ J (a s) (w s)) 0 +
      (deriv (fun t => fderiv ℝ J (a t) (w t)) s) 1) + S 0 =
      (p - 1) * (fderiv ℝ J (a s) (w s)) 0 +
        (deriv (fun t => fderiv ℝ J (a t) (w t)) s) 1 +
        (fderiv ℝ J (a s) (profileJetCovectorDeriv 0 v 0)) 0 +
        (fderiv ℝ J (a s) (profileJetCovectorDeriv 0 v 1)) 1 +
        ℓ 0 * J (a s) 0 + ℓ 1 * J (a s) 1 := by
    rw [hS₀]
    ring
  rw [funext he, ← hd]
  exact h

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.hasDerivAt_profileResidualJet_firstWavelength
