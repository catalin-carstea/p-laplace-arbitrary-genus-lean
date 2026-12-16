import Proof.WolffCellShift
import Proof.WolffFastLinearization

open Filter Function
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The two fast jet entries of a scalar perturbation on the circle. -/
noncomputable def fastVariationVector (R : ℝ → ℝ) (s : ℝ) : E :=
  WithLp.toLp 2 ![R s, deriv R s]

private theorem contDiff_circleVector {u v : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s => (WithLp.toLp 2 ![u s, v s] : E)) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun s => (![u s, v s] : Fin 2 → ℝ)) := by
    apply contDiff_pi.2
    intro i
    fin_cases i
    · exact hu
    · exact hv
  exact L.contDiff.comp h

private theorem contDiff_fastVariationVector {R : ℝ → ℝ} (hR : ContDiff ℝ (⊤ : ℕ∞) R) :
    ContDiff ℝ (⊤ : ℕ∞) (fastVariationVector R) :=
  contDiff_circleVector hR ((contDiff_infty_iff_deriv.mp hR).2)

/-- The fast linearization at a scaled and translated profile is the
shifted periodic cell operator times the exact homogeneity factor. -/
theorem hasDerivAt_fastProfileFluxResidual_cell {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : ContDiff ℝ 2 J) (A θ : ℝ) (hA : 0 < A)
    (hJnear : ∀ s, J =ᶠ[𝓝 (A • fastProfileVector hp (s + θ))] radialPFlux p)
    (R : ℝ → ℝ) (hR : ContDiff ℝ (⊤ : ℕ∞) R) (s : ℝ) :
    let a (t : ℝ) := A • fastProfileVector hp (t + θ)
    let w := fastVariationVector R
    HasDerivAt (fun r : ℝ => fastProfileFluxResidual p J (a s + r • w s)
      (deriv a s + r • deriv w s)) (A ^ (p - 2) * shiftedCellOperator hp θ R s) 0 := by
  let a (t : ℝ) := A • fastProfileVector hp (t + θ)
  let w := fastVariationVector R
  have ha₀ : ContDiff ℝ (⊤ : ℕ∞) (fastProfileVector hp) :=
    contDiff_circleVector ((profile_smooth hp).of_le le_top) ((velocity_smooth hp).of_le le_top)
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t + θ) :=
    contDiff_id.add contDiff_const
  have hAconst : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => A) := contDiff_const
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := hAconst.smul (ha₀.comp ht)
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_fastVariationVector hR
  let V (t : ℝ) := fderiv ℝ J (a t) (w t)
  let M₀ (t : ℝ) := B11 hp (t + θ) * R t + B12 hp (t + θ) * deriv R t
  let M₁ (t : ℝ) := B12 hp (t + θ) * R t + B22 hp (t + θ) * deriv R t
  have hcoeff (t : ℝ) : V t 0 = A ^ (p - 2) * M₀ t ∧ V t 1 = A ^ (p - 2) * M₁ t := by
    have hn : fastProfileVector hp (t + θ) ≠ 0 :=
      norm_pos_iff.mp (by rw [norm_fastProfileVector]; exact amplitude_pos hp _)
    have h := fderiv_radialPFlux_fastProfileVector hp (t + θ) (w t)
    dsimp only at h
    dsimp only [V, a]
    rw [(hJnear t).fderiv_eq, fderiv_radialPFlux_smul p hA hn]
    constructor
    · change A ^ (p - 2) * (fderiv ℝ (radialPFlux p) (fastProfileVector hp (t + θ)) (w t)) 0 = _
      rw [h.1]
      rfl
    · change A ^ (p - 2) * (fderiv ℝ (radialPFlux p) (fastProfileVector hp (t + θ)) (w t)) 1 = _
      rw [h.2]
      rfl
  have hV : ContDiff ℝ 1 V :=
    ((hJ.fderiv_right (m := 1) (by norm_num)).comp (ha.of_le (by simp))).clm_apply
      (hw.of_le (by simp))
  have hderiv : deriv V s 1 = A ^ (p - 2) * deriv M₁ s := by
    let e₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have h := (e₁.hasFDerivAt.comp_hasDerivAt s
      ((hV.differentiable one_ne_zero s).hasDerivAt)).deriv
    change deriv (fun t => V t 1) s = deriv V s 1 at h
    rw [funext (fun t => (hcoeff t).2), deriv_const_mul_field] at h
    exact h.symm
  have H := hasDerivAt_fastProfileFluxResidual_perturbation p J hJ
    ((ha.differentiable (by simp) s).hasDerivAt) ((hw.differentiable (by simp) s).hasDerivAt)
  change HasDerivAt _ ((p - 1) * V s 0 + deriv V s 1) 0 at H
  rw [(hcoeff s).1, hderiv] at H
  convert H using 1
  change A ^ (p - 2) * ((p - 1) * M₀ s + deriv M₁ s) = _
  ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.hasDerivAt_fastProfileFluxResidual_cell
