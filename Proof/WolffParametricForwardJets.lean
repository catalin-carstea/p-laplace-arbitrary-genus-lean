import Proof.WolffParametricAdaptedJacobian
import Proof.WolffUniformFastCoefficient
import Proof.WolffEuclideanModulatedAdaptation

noncomputable section

open Function Set
open scoped ContDiff

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
local notation "matrixOperator" => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
variable {ι : Type*} [Fintype ι]

/-- The actual forward adaptation has a uniformly bounded first
derivative and uniformly bounded scaled second derivative on every
protected slow window. -/
theorem exists_finite_parametricAdaptation_forwardJets {p : ℝ} (hp : 1 < p)
    (b θ : ι → ℝ × E → ℝ) (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (hθ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (θ i))
    (K : ι → Set E) (hK : ∀ i, IsCompact (K i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0 : ℝ) 1, ∀ i q, q ∈ K i →
      let F := euclideanModulatedAdaptation hp h ((b i).curry h) ((θ i).curry h)
      ‖iteratedFDeriv ℝ 1 F q‖ ≤ C ∧ h * ‖iteratedFDeriv ℝ 2 F q‖ ≤ C := by
  let P (i : ι) (z : ℝ × (E × ℝ)) := matrixOperator (parametricAdaptedJacobian hp (b i) (θ i) z)
  have hP (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (P i) :=
    contDiff_matrixOperator (contDiff_parametricAdaptedJacobian hp (b i) (θ i) (hb i) (hθ i))
  have hPper (i : ι) (h : ℝ) (q : E) : Periodic (fun s => P i (h,q,s)) (period p) :=
    fun s => congrArg (fun A : Mat₂ => matrixOperator A)
      (periodic_parametricAdaptedJacobian hp (b i) (θ i) h q s)
  obtain ⟨C,hC,hJets⟩ := exists_uniform_fastCoefficient_scaledJetBound P hP
    (fun _ => Y) K hK (period_pos hp) hPper 1
  refine ⟨C,hC,?_⟩
  intro h hh i q hq F
  have hD : fderiv ℝ F = (fun x => P i (h,x)) ∘ fastPhaseGraph Y h := by
    funext y
    have hy : fastPhaseGraph Y h y = (y,y 1/h) := by
      change (y,h⁻¹ * y 1) = _
      rw [div_eq_mul_inv,mul_comm (y 1)]
    rw [Function.comp_apply,hy]
    exact (hasFDerivAt_parametricAdaptedJacobian hp hh.1.ne'
      (b i) (θ i) (hb i) (hθ i) y).fderiv
  constructor
  · rw [norm_iteratedFDeriv_one,hD]
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using hJets h hh i 0 (by decide) q hq
  · rw [← norm_iteratedFDeriv_fderiv (n := 1),hD]
    simpa only [pow_one] using hJets h hh i 1 le_rfl q hq

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_finite_parametricAdaptation_forwardJets
