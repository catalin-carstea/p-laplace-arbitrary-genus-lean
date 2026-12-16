import MetricSupport.Flux
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace PLaplaceGenus

open Matrix

/-- The coordinate vector density whose pairing with a test covector is the flux. -/
noncomputable def fluxVector (p : ℝ) (G : Mat₂) (v : Covector) : Covector :=
  (Real.sqrt G.det * lengthSq G v ^ ((p - 2) / 2)) • (G⁻¹ *ᵥ v)

theorem dotProduct_fluxVector (p : ℝ) (G : Mat₂) (v w : Covector) :
    w ⬝ᵥ fluxVector p G v = fluxPair p G v w := by
  rw [fluxVector, dotProduct_smul, smul_eq_mul, fluxPair]

/-- Away from zero the conductivity is the full Fréchet derivative of
the pointwise flux, in every exponent range. -/
theorem hasFDerivAt_fluxVector (p : ℝ) {G : Mat₂} (hG : G.PosDef)
    {v : Covector} (hv : v ≠ 0) :
    HasFDerivAt (fluxVector p G) (conductivity p G v).mulVecLin.toContinuousLinearMap v := by
  have hvq : 0 < lengthSq G v := hG.inv.dotProduct_mulVec_pos hv
  let B : Covector →L[ℝ] Covector := G⁻¹.mulVecLin.toContinuousLinearMap
  have hq : DifferentiableAt ℝ (lengthSq G) v := by
    change DifferentiableAt ℝ (fun z : Covector => z ⬝ᵥ B z) v
    unfold dotProduct
    fun_prop
  have hPow : DifferentiableAt ℝ (fun z => lengthSq G z ^ ((p - 2) / 2)) v :=
    (Real.differentiableAt_rpow_const_of_ne _ hvq.ne').comp v hq
  have hvec : DifferentiableAt ℝ (fluxVector p G) v := by
    change DifferentiableAt ℝ
      (fun z => (Real.sqrt G.det * lengthSq G z ^ ((p - 2) / 2)) • B z) v
    exact (hPow.const_mul (Real.sqrt G.det)).smul B.differentiableAt
  convert hvec.hasFDerivAt using 1
  apply ContinuousLinearMap.ext
  intro h
  funext i
  let L : Covector →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hline : HasDerivAt (fun t : ℝ => v + t • h) h 0 := by
    change HasDerivAt ((fun _ : ℝ => v) + fun t : ℝ => t • h) h 0
    simpa only [id_eq, one_smul, zero_add] using
      (hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).smul_const h)
  have hComp := (L.hasFDerivAt.comp v hvec.hasFDerivAt).comp_hasDerivAt_of_eq 0 hline
    (by rw [zero_smul, add_zero])
  have hDir := (hasDerivAt_fluxPair p hG hv h (Pi.single i 1))
  have hfun : (fun t : ℝ => fluxPair p G (v + t • h) (Pi.single i 1)) =
      fun t => L (fluxVector p G (v + t • h)) := by
    funext t
    rw [← dotProduct_fluxVector]
    simp [L]
  rw [hfun] at hDir
  have hComp' : HasDerivAt (fun t : ℝ => L (fluxVector p G (v + t • h)))
      (L (fderiv ℝ (fluxVector p G) v h)) 0 := by
    simpa [Function.comp_def] using hComp
  simpa [L] using hDir.unique hComp'

end PLaplaceGenus
