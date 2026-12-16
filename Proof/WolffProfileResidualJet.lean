import Proof.WolffCellFluxDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Function Matrix
open scoped ContDiff BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A scalar profile jet in the order x, y, s. The second derivative
array has the outer derivative as its first index. -/
abbrev ProfileJet := ℝ × ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ))

private noncomputable def twoVector (x y : ℝ) : E := WithLp.toLp 2 ![x,y]

private theorem contDiff_twoVector {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => twoVector (f x) (g x)) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x => (![f x, g x] : Fin 2 → ℝ)) := by
    apply contDiff_pi.2
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact L.contDiff.comp hs

/-- The normalized fast and slow gradient of the profile. -/
noncomputable def profileJetCovector (h : ℝ) (v : ProfileJet) : E :=
  twoVector (v.1 + h * v.2.1 0) (v.2.1 2 + h * v.2.1 1)

theorem contDiff_profileJetCovector :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ProfileJet => profileJetCovector z.1 z.2) := by
  apply contDiff_twoVector <;> fun_prop

/-- Differentiation of the normalized covector in one of x, y, s. -/
noncomputable def profileJetCovectorDeriv (h : ℝ) (v : ProfileJet) (i : Fin 3) : E :=
  twoVector (v.2.1 i + h * v.2.2 i 0) (v.2.2 i 2 + h * v.2.2 i 1)

/-- The normalized residual on second-order profile jets. The supplied
flux can be a smooth extension from the noncritical range. -/
noncomputable def profileResidualJet (p : ℝ) (J : E → E) (ℓ : Fin 2 → ℝ)
    (h : ℝ) (v : ProfileJet) : ℝ :=
  let z := profileJetCovector h v
  let V := J z
  let G (i : Fin 3) := fderiv ℝ J z (profileJetCovectorDeriv h v i)
  (p - 1) * V 0 + G 2 1 + h * (G 0 0 + G 1 1 + ℓ 0 * V 0 + ℓ 1 * V 1)

/-- The jet residual is smooth jointly in the wavelength, weight gradient,
and all profile jet entries. -/
theorem contDiff_profileResidualJet (p : ℝ) (J : E → E)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) J) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ((Fin 2 → ℝ) × ProfileJet) =>
        profileResidualJet p J q.2.1 q.1 q.2.2) := by
  let X := ℝ × ((Fin 2 → ℝ) × ProfileJet)
  let z (q : X) := profileJetCovector q.1 q.2.2
  let Z (i : Fin 3) (q : X) := profileJetCovectorDeriv q.1 q.2.2 i
  have hz : ContDiff ℝ (⊤ : ℕ∞) z := by
    apply contDiff_twoVector <;> fun_prop
  have hZ (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (Z i) := by
    apply contDiff_twoVector <;> fun_prop
  have hD := (hJ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp hz
  have hV (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun q => J (z q) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hJ.comp hz)
  have hG (i : Fin 3) (j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
      (fun q => fderiv ℝ J (z q) (Z i q) j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hD.clm_apply (hZ i))
  change ContDiff ℝ (⊤ : ℕ∞) (fun q : X =>
    (p - 1) * J (z q) 0 + fderiv ℝ J (z q) (Z 2 q) 1 +
      q.1 * (fderiv ℝ J (z q) (Z 0 q) 0 + fderiv ℝ J (z q) (Z 1 q) 1 +
        q.2.1 0 * J (z q) 0 + q.2.1 1 * J (z q) 1))
  fun_prop


private theorem fderiv_twoVector_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} {x : X} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (w : X) : fderiv ℝ (fun y => twoVector (f y) (g y)) x w =
      twoVector (fderiv ℝ f x w) (fderiv ℝ g x w) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  let V (y : X) : Fin 2 → ℝ := ![f y, g y]
  let D : Fin 2 → X →L[ℝ] ℝ := ![fderiv ℝ f x, fderiv ℝ g x]
  have hV : HasFDerivAt V (ContinuousLinearMap.pi D) x := by
    apply hasFDerivAt_pi.2
    intro i
    fin_cases i
    · exact hf.hasFDerivAt
    · exact hg.hasFDerivAt
  have hd := DFunLike.congr_fun (L.hasFDerivAt.comp x hV).fderiv w
  change fderiv ℝ (fun y => twoVector (f y) (g y)) x w =
    L (fun i => D i w) at hd
  rw [hd]
  ext i
  fin_cases i <;> rfl

section Directional

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The scalar derivative in a smooth vector field on the product of a
slow chart and the phase line. -/
noncomputable def profileDirection (Y : X → X) (u : X → ℝ) (x : X) : ℝ :=
  fderiv ℝ u x (Y x)

/-- The jet formed by the actual first and second directional derivatives. -/
noncomputable def profileJetOf (Y : Fin 3 → X → X) (u : X → ℝ) (x : X) : ProfileJet :=
  (u x, fun i => profileDirection (Y i) u x,
    fun i j => profileDirection (Y i) (profileDirection (Y j) u) x)

private theorem fderiv_profileJetCovector_apply (h : ℝ) {Y : Fin 3 → X → X}
    {u : X → ℝ} {x : X} (hu : DifferentiableAt ℝ u x)
    (hY : ∀ i, DifferentiableAt ℝ (profileDirection (Y i) u) x) (i : Fin 3) :
    fderiv ℝ (fun y => profileJetCovector h (profileJetOf Y u y)) x (Y i x) =
      profileJetCovectorDeriv h (profileJetOf Y u x) i := by
  let v (j : Fin 3) := profileDirection (Y j) u
  have hA : HasFDerivAt (fun y => u y + h * v 0 y)
      (fderiv ℝ u x + h • fderiv ℝ (v 0) x) x :=
    hu.hasFDerivAt.add ((hY 0).hasFDerivAt.const_mul h)
  have hB : HasFDerivAt (fun y => v 2 y + h * v 1 y)
      (fderiv ℝ (v 2) x + h • fderiv ℝ (v 1) x) x :=
    (hY 2).hasFDerivAt.add ((hY 1).hasFDerivAt.const_mul h)
  change fderiv ℝ (fun y => twoVector (u y + h * v 0 y) (v 2 y + h * v 1 y)) x (Y i x) = _
  rw [fderiv_twoVector_apply hA.differentiableAt hB.differentiableAt,
    hA.fderiv, hB.fderiv]
  rfl

/-- The jet formula is the flux divergence in the chosen slow and fast
directions. It uses the actual differential of the composed flux. -/
theorem profileResidualJet_eq_directional (p h : ℝ) (J : E → E) (ℓ : Fin 2 → ℝ)
    {Y : Fin 3 → X → X} {u : X → ℝ} {x : X} (hu : DifferentiableAt ℝ u x)
    (hY : ∀ i, DifferentiableAt ℝ (profileDirection (Y i) u) x)
    (hJ : DifferentiableAt ℝ J (profileJetCovector h (profileJetOf Y u x))) :
    let flux (y : X) := J (profileJetCovector h (profileJetOf Y u y))
    profileResidualJet p J ℓ h (profileJetOf Y u x) =
      (p - 1) * flux x 0 + (fderiv ℝ flux x (Y 2 x)) 1 +
      h * ((fderiv ℝ flux x (Y 0 x)) 0 + (fderiv ℝ flux x (Y 1 x)) 1 +
        ℓ 0 * flux x 0 + ℓ 1 * flux x 1) := by
  let Z (y : X) := profileJetCovector h (profileJetOf Y u y)
  have hZ : DifferentiableAt ℝ Z x := by
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
    apply L.differentiableAt.comp x
    apply differentiableAt_pi.2
    intro i
    fin_cases i
    · exact hu.add ((hY 0).const_mul h)
    · exact (hY 2).add ((hY 1).const_mul h)
  have hcomp : fderiv ℝ (J ∘ Z) x = (fderiv ℝ J (Z x)).comp (fderiv ℝ Z x) :=
    (hJ.hasFDerivAt.comp x hZ.hasFDerivAt).fderiv
  change _ = (p - 1) * J (Z x) 0 + (fderiv ℝ (J ∘ Z) x (Y 2 x)) 1 +
    h * ((fderiv ℝ (J ∘ Z) x (Y 0 x)) 0 + (fderiv ℝ (J ∘ Z) x (Y 1 x)) 1 +
      ℓ 0 * J (Z x) 0 + ℓ 1 * J (Z x) 1)
  simp only [profileResidualJet, hcomp, ContinuousLinearMap.comp_apply,
    Z, fderiv_profileJetCovector_apply h hu hY]

end Directional

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.contDiff_profileResidualJet
#print axioms PLaplaceGenus.Wolff.profileResidualJet_eq_directional
