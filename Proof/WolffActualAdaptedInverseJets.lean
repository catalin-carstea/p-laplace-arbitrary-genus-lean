import Proof.WolffUniformInverseAdaptedChart
import Proof.WolffEuclideanModulatedAdaptation

noncomputable section

open Function Matrix Set
open scoped ContDiff Matrix

namespace PLaplaceGenus.Wolff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Axis" => EuclideanSpace.single (𝕜 := ℝ)
local notation "Y" => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
local notation "matrixOperator" => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)

/-- The smooth matrix of the two slow modulation differentials. -/
def slowModulationJacobian (b θ : Plane → ℝ) (q : Plane) : Mat₂ :=
  fun i j => ![fderiv ℝ b q, fderiv ℝ θ q] i (Axis j 1)

theorem contDiff_slowModulationJacobian (b θ : Plane → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q => slowModulationJacobian b θ q i j) := by
  fin_cases i
  · exact (hb.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  · exact (hθ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- Every smooth inverse of the actual adapted chart has uniform scaled
first and second derivatives on a compact slow-coordinate window. -/
theorem exists_actualAdapted_inverseJetBound {p : ℝ} (hp : 1 < p)
    (b θ : Plane → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    {K U : Set Plane} (hK : IsCompact K) (hU : IsOpen U)
    (β : ℝ → Plane → Plane) (S : ℝ → Set Plane)
    {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ h ∈ Ioc (0 : ℝ) ε, IsOpen (S h))
    (hSmooth : ∀ h ∈ Ioc (0 : ℝ) ε,
      ContDiffOn ℝ 2 (euclideanModulatedAdaptation hp h b θ) U ∧
      ContDiffOn ℝ 2 (β h) (S h))
    (hInv : ∀ h ∈ Ioc (0 : ℝ) ε,
      EqOn (β h ∘ euclideanModulatedAdaptation hp h b θ) id U ∧
      EqOn (euclideanModulatedAdaptation hp h b θ ∘ β h) id (S h))
    (hMap : ∀ h ∈ Ioc (0 : ℝ) ε, MapsTo (β h) (S h) (U ∩ K)) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ε' ≤ 1 ∧ ∃ A : ℝ, 1 ≤ A ∧
      ∀ h ∈ Ioc (0 : ℝ) ε', ∀ x ∈ S h,
        ‖iteratedFDeriv ℝ 1 (β h) x‖ ≤ A ∧ h * ‖iteratedFDeriv ℝ 2 (β h) x‖ ≤ A := by
  let D := slowModulationJacobian b θ
  let Q := modulatedAdaptedJointJacobian hp θ D
  let P (z : ℝ × (Plane × ℝ)) := matrixOperator (Q z)
  have hD := contDiff_slowModulationJacobian b θ hb hθ
  have hDc : Continuous D := continuous_pi fun i => continuous_pi fun j => (hD i j).continuous
  obtain ⟨η,a,hη,ha,hgap⟩ := exists_det_gap_modulatedAdaptedJointJacobian hp θ D hK hDc.continuousOn
  let ζ := min (min ε η) 1
  have hζ : 0 < ζ := lt_min (lt_min hε hη) zero_lt_one
  have hζε : ζ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hζη : ζ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hζ₁ : ζ ≤ 1 := min_le_right _ _
  have hdom (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) ζ) : h ∈ Ioc (0 : ℝ) ε :=
    ⟨hh.1,hh.2.trans hζε⟩
  have hQ := contDiff_modulatedAdaptedJointJacobian hp θ hθ D hD
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := contDiff_matrixOperator hQ
  have hper (h : ℝ) (q : Plane) : Periodic (fun s => P (h,q,s)) (period p) :=
    fun s => congrArg (fun A : Mat₂ => matrixOperator A)
      (periodic_modulatedAdaptedJointJacobian hp θ D h q s)
  have hs (h : ℝ) (q : Plane) : fastPhaseGraph Y h q = (q,q 1/h) := by
    change (q,h⁻¹ * q 1) = _
    rw [div_eq_mul_inv, mul_comm (q 1)]
  refine ⟨ζ,hζ,hζε,hζ₁, exists_uniform_inverseAdaptedChartJets P hP Y (period_pos hp) hper
    ha hK hζ₁ (fun h => euclideanModulatedAdaptation hp h b θ) β (fun _ => U) S
    (fun h hh => ⟨hU,hS h (hdom h hh)⟩) (fun h hh => hSmooth h (hdom h hh))
    (fun h hh => hInv h (hdom h hh)) (fun h hh => hMap h (hdom h hh)) ?_ ?_⟩
  · intro h hh q _
    rw [hs]
    exact (hasFDerivAt_euclideanModulatedAdaptation hp hh.1.ne' b θ q
      ((hb.differentiable (by simp)) q) ((hθ.differentiable (by simp)) q)).fderiv
  · intro h hh q hq
    rw [hs, show P (h,q,q 1/h) = matrixOperator (Q (h,q,q 1/h)) from rfl,
      euclideanJacobian_matrixOperator]
    exact (hgap h ⟨hh.1,hh.2.trans hζη⟩ q hq.2 _).trans (le_abs_self _)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_actualAdapted_inverseJetBound
