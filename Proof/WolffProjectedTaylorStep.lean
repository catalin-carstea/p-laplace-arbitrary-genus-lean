import Proof.WolffCellLinearization
import Proof.WolffProfileResidualJet
import Proof.WolffTaylorCorrection

open Filter Function
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

noncomputable def frozenProfileResidual (p : ℝ) (J : E → E) (ℓ : Fin 2 → ℝ)
    (z : ℝ × ProfileJet) : ℝ :=
  profileResidualJet p J ℓ z.1 z.2

set_option maxHeartbeats 3000000 in
theorem contDiff_frozenProfileResidual (p : ℝ) (J : E → E)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) J) (ℓ : Fin 2 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (frozenProfileResidual p J ℓ) := by
  let e (x : ℝ × ProfileJet) : ℝ × ((Fin 2 → ℝ) × ProfileJet) := (x.1,ℓ,x.2)
  have h₁ : ContDiff ℝ (⊤ : ℕ∞) (Prod.fst : ℝ × ProfileJet → ℝ) := contDiff_fst
  have h₂ : ContDiff ℝ (⊤ : ℕ∞) (Prod.snd : ℝ × ProfileJet → ProfileJet) := contDiff_snd
  have he : ContDiff ℝ (⊤ : ℕ∞) e := h₁.prodMk ((contDiff_const (c := ℓ)).prodMk h₂)
  have hComposition := (contDiff_profileResidualJet p J hJ).comp he
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun x : ℝ × ProfileJet => profileResidualJet p J ℓ x.1 x.2) at hComposition ⊢
  exact hComposition

private theorem covector_zero_add_smul (v w : ProfileJet) (r : ℝ) :
    profileJetCovector 0 (v + r • w) =
      profileJetCovector 0 v + r • profileJetCovector 0 w := by
  ext i
  fin_cases i
  · change v.1 + r * w.1 + 0 * _ = (v.1 + 0 * _) + r * (w.1 + 0 * _)
    simp
  · change v.2.1 2 + r * w.2.1 2 + 0 * _ =
      (v.2.1 2 + 0 * _) + r * (w.2.1 2 + 0 * _)
    simp

private theorem covectorDeriv_zero_add_smul (v w : ProfileJet) (r : ℝ) :
    profileJetCovectorDeriv 0 (v + r • w) 2 =
      profileJetCovectorDeriv 0 v 2 + r • profileJetCovectorDeriv 0 w 2 := by
  ext i
  fin_cases i
  · change v.2.1 2 + r * w.2.1 2 + 0 * _ =
      (v.2.1 2 + 0 * _) + r * (w.2.1 2 + 0 * _)
    simp
  · change v.2.2 2 2 + r * w.2.2 2 2 + 0 * _ =
      (v.2.2 2 2 + 0 * _) + r * (w.2.2 2 2 + 0 * _)
    simp

/-- The wavelength-dependent residual has the shifted cell operator
as its profile differential at zero. Its slow entries are arbitrary. -/
theorem fderiv_frozenProfileResidual_cell {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : ContDiff ℝ (⊤ : ℕ∞) J) (ℓ : Fin 2 → ℝ)
    (A θ : ℝ) (hA : 0 < A)
    (hJnear : ∀ s, J =ᶠ[𝓝 (A • fastProfileVector hp (s + θ))] radialPFlux p)
    (R : ℝ → ℝ) (hR : ContDiff ℝ (⊤ : ℕ∞) R) (s : ℝ) (v w : ProfileJet)
    (hv : profileJetCovector 0 v = A • fastProfileVector hp (s + θ))
    (hv' : profileJetCovectorDeriv 0 v 2 =
      deriv (fun t => A • fastProfileVector hp (t + θ)) s)
    (hw : profileJetCovector 0 w = fastVariationVector R s)
    (hw' : profileJetCovectorDeriv 0 w 2 = deriv (fastVariationVector R) s) :
    fderiv ℝ (frozenProfileResidual p J ℓ) (0,v) (0,w) =
      A ^ (p - 2) * shiftedCellOperator hp θ R s := by
  have hpath : HasDerivAt (fun r : ℝ => ((0 : ℝ), v + r • w)) (0,w) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v)
    simpa only [id_eq, one_smul] using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk h
  have hF := ((contDiff_frozenProfileResidual p J hJ ℓ).differentiable (by simp) (0,v)).hasFDerivAt
  have hd := hF.comp_hasDerivAt_of_eq 0 hpath (by simp)
  have he (r : ℝ) : frozenProfileResidual p J ℓ (0,v + r • w) =
      fastProfileFluxResidual p J (A • fastProfileVector hp (s + θ) + r • fastVariationVector R s)
        (deriv (fun t => A • fastProfileVector hp (t + θ)) s + r • deriv (fastVariationVector R) s) := by
    simp only [frozenProfileResidual, profileResidualJet, zero_mul, add_zero,
      covector_zero_add_smul, covectorDeriv_zero_add_smul, hv, hv', hw, hw',
      fastProfileFluxResidual]
  change HasDerivAt (fun r : ℝ => frozenProfileResidual p J ℓ (0,v + r • w)) _ 0 at hd
  rw [funext he] at hd
  exact hd.unique (hasDerivAt_fastProfileFluxResidual_cell hp J
    (hJ.of_le (WithTop.coe_le_coe.mpr le_top)) A θ hA hJnear R hR s)

/-- A j-th order cell correction changes only the j-th coefficient
among the first j+1 residual coefficients. -/
theorem iteratedDeriv_frozenProfileResidual_cell {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : ContDiff ℝ (⊤ : ℕ∞) J) (ℓ : Fin 2 → ℝ)
    (A θ : ℝ) (hA : 0 < A)
    (hJnear : ∀ s, J =ᶠ[𝓝 (A • fastProfileVector hp (s + θ))] radialPFlux p)
    (R : ℝ → ℝ) (hR : ContDiff ℝ (⊤ : ℕ∞) R) (s : ℝ)
    (v : ℝ → ProfileJet) (w : ProfileJet) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hv₀ : profileJetCovector 0 (v 0) = A • fastProfileVector hp (s + θ))
    (hv₀' : profileJetCovectorDeriv 0 (v 0) 2 =
      deriv (fun t => A • fastProfileVector hp (t + θ)) s)
    (hw : profileJetCovector 0 w = fastVariationVector R s)
    (hw' : profileJetCovectorDeriv 0 w 2 = deriv (fastVariationVector R) s)
    {j n : ℕ} (hj : 0 < j) (hn : n ≤ j) :
    iteratedDeriv n (fun h => frozenProfileResidual p J ℓ (h, v h + h ^ j • w)) 0 =
      iteratedDeriv n (fun h => frozenProfileResidual p J ℓ (h, v h)) 0 +
        if n = j then (j.factorial : ℝ) * (A ^ (p - 2) * shiftedCellOperator hp θ R s)
        else 0 := by
  have h := iteratedDeriv_of_scaled_correction (frozenProfileResidual p J ℓ) v (fun _ => w)
    (contDiff_frozenProfileResidual p J hJ ℓ) hv contDiff_const hj hn
  rw [fderiv_frozenProfileResidual_cell hp J hJ ℓ A θ hA hJnear R hR s
    (v 0) w hv₀ hv₀' hw hw'] at h
  exact h

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.fderiv_frozenProfileResidual_cell
#print axioms PLaplaceGenus.Wolff.iteratedDeriv_frozenProfileResidual_cell
