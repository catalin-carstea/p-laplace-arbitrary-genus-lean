import Proof.WolffJointPiolaCoefficient

noncomputable section

open Function Matrix Set
open scoped ContDiff Matrix

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth periodic joint reads for the entries of the coframe transpose
and the Piola matrix, together with the final dividing coefficient. -/
theorem exists_smoothPeriodic_remainderCoefficientReads {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ)
    (θ γ : E → ℝ) (D : E → Mat₂)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hγpos : ∀ x, 0 < γ x)
    (hD : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => D x i j))
    {K : Set E} (hK : IsCompact K) :
    let Q := modulatedAdaptedJointJacobian hp θ D
    ∃ ε : ℝ, 0 < ε ∧
      ∃ f : Option (Bool × (Fin 2 × Fin 2)) → ℝ × (E × ℝ) → ℝ,
        (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) ∧
        (∀ i h x, Periodic (fun s => f i (h,x,s)) (period p)) ∧
        ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x ∈ K, ∀ s,
          f none (h,x,s) = (κ * γ x)⁻¹ ∧
          (∀ i j, f (some (false,(i,j))) (h,x,s) = (Q (h,x,s))ᵀ i j) ∧
          (∀ i j, f (some (true,(i,j))) (h,x,s) =
            (γ x * (Q (h,x,s)).det⁻¹) * Q (h,x,s) i j) := by
  intro Q
  obtain ⟨ε,hε,G,hG,hGper,hGread⟩ := exists_modulatedJointPiolaWeight hp θ γ D hθ hγ hD hK
  let f : Option (Bool × (Fin 2 × Fin 2)) → ℝ × (E × ℝ) → ℝ
    | none => fun z => (κ * γ z.2.1)⁻¹
    | some (false,(i,j)) => fun z => Q z j i
    | some (true,(i,j)) => fun z => G z i j
  refine ⟨ε,hε,f,?_,?_,fun h hh x hx s => ⟨rfl,fun _ _ => rfl,hGread h hh x hx s⟩⟩
  · rintro (_ | ⟨b,i,j⟩)
    · exact (contDiff_const.mul (hγ.comp contDiff_snd.fst)).inv
        (fun z => (mul_pos hκ (hγpos z.2.1)).ne')
    · cases b
      · exact contDiff_modulatedAdaptedJointJacobian hp θ hθ D hD j i
      · exact hG i j
  · rintro (_ | ⟨b,i,j⟩) h x s
    · rfl
    · cases b
      · exact congrArg (fun m : Mat₂ => m j i)
          (periodic_modulatedAdaptedJointJacobian hp θ D h x s)
      · exact congrArg (fun m : Mat₂ => m i j) (hGper h x s)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_smoothPeriodic_remainderCoefficientReads
