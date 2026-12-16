import Proof.WolffFastLinearization
import Proof.WolffDivergence

open Filter Function
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem differentiable_fastProfileVector {p : ℝ} (hp : 1 < p) :
    Differentiable ℝ (fastProfileVector hp) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  apply L.differentiable.comp
  apply differentiable_pi.2
  intro i
  fin_cases i
  · exact (profile_smooth hp).differentiable (by simp)
  · exact (velocity_smooth hp).differentiable (by simp)

/-- The divergence equation for the Wolff profile gives an exact zero
for the constant residual coefficient at every amplitude and shift. -/
theorem fastProfileFluxResidual_base_zero {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : Differentiable ℝ J) (A θ : ℝ) (hA : 0 < A)
    (hJnear : ∀ s, J =ᶠ[𝓝 (A • fastProfileVector hp (s + θ))] radialPFlux p)
    (s : ℝ) :
    let a (t : ℝ) := A • fastProfileVector hp (t + θ)
    fastProfileFluxResidual p J (a s) (deriv a s) = 0 := by
  let a (t : ℝ) := A • fastProfileVector hp (t + θ)
  let e₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have ha : Differentiable ℝ a := by
    have ht : Differentiable ℝ (fun t : ℝ => t + θ) :=
      differentiable_id.add (differentiable_const θ)
    exact ((differentiable_fastProfileVector hp).comp ht).const_smul A
  have hvalue (t : ℝ) : J (a t) =
      (A ^ (p - 1) * amplitude hp (t + θ) ^ (p - 2)) • fastProfileVector hp (t + θ) := by
    rw [(hJnear t).eq_of_nhds]
    change ‖A • fastProfileVector hp (t + θ)‖ ^ (p - 2) •
      (A • fastProfileVector hp (t + θ)) = _
    rw [norm_smul, Real.norm_of_nonneg hA.le, norm_fastProfileVector,
      Real.mul_rpow hA.le (amplitude_pos hp _).le, smul_smul,
      show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hA, Real.rpow_one]
    congr 1
    ring
  have hx : J (a s) 0 =
      A ^ (p - 1) * (amplitude hp (s + θ) ^ (p - 2) * profile hp (s + θ)) := by
    rw [hvalue]
    change (A ^ (p - 1) * amplitude hp (s + θ) ^ (p - 2)) * profile hp (s + θ) = _
    ring
  have hy (t : ℝ) : J (a t) 1 = A ^ (p - 1) * flux hp (t + θ) := by
    rw [hvalue]
    change (A ^ (p - 1) * amplitude hp (t + θ) ^ (p - 2)) * velocity hp (t + θ) = _
    unfold flux
    ring
  have hcomp := e₁.hasFDerivAt.comp_hasDerivAt s
    ((hJ (a s)).hasFDerivAt.comp_hasDerivAt s (ha s).hasDerivAt)
  have hs := ((flux_hasDerivAt hp (s + θ)).comp s
    ((hasDerivAt_id s).add_const θ)).const_mul (A ^ (p - 1))
  change HasDerivAt (fun t => J (a t) 1) (fderiv ℝ J (a s) (deriv a s) 1) s at hcomp
  rw [funext hy] at hcomp
  have hderiv := hcomp.unique hs
  simp only [mul_one] at hderiv
  change (p - 1) * J (a s) 0 + fderiv ℝ J (a s) (deriv a s) 1 = 0
  rw [hx, hderiv]
  ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.fastProfileFluxResidual_base_zero
