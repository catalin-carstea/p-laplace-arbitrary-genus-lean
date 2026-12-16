import Proof.WolffPhysicalAdjointCoefficients

namespace PLaplaceGenus.Wolff

/-- Common bound for the three scaled error arrays of the physical
transpose. The coefficient and jet bounds are uniform in the wavelength. -/
theorem exists_uniform_bound_physicalAdjointErrors
    {X : Type*} (p K M : ℝ) (hK : 0 ≤ K)
    (E B : ℝ → X → Mat₂) (D : ℝ → X → Fin 2 → Mat₂)
    (ℓ : ℝ → X → Covector) (Dℓ : ℝ → X → Fin 2 → Covector)
    (valid : ℝ → X → Prop)
    (hBound : ∀ h, 0 < h → ∀ x, valid h x →
      (∀ i j, |E h x i j| ≤ K) ∧ (∀ i j, |B h x i j| ≤ M) ∧
      (∀ k i j, |D h x k i j| ≤ K) ∧ (∀ i, |ℓ h x i| ≤ K) ∧
      (∀ k i, |h * Dℓ h x k i| ≤ K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ 1 → ∀ x, valid h x →
      (∀ i j, |h * E h x i j| ≤ C * h) ∧
      (∀ j, |h * correctionAdjointDriftFactor p (E h x) (B h x) (D h x) (ℓ h x) j| ≤ C * h) ∧
      |h * correctionAdjointMassFactor p h (E h x) (B h x) (D h x) (ℓ h x) (Dℓ h x)| ≤ C * h := by
  let J := (|p| + 2 + 2*M) * K
  let T := (3*|p-1| + 6*M + 4*K) * K
  let C := max K (max J T)
  have hKC : K ≤ C := le_max_left _ _
  have hJC : J ≤ C := (le_max_left J T).trans (le_max_right _ _)
  have hTC : T ≤ C := (le_max_right J T).trans (le_max_right _ _)
  refine ⟨C,hK.trans hKC,fun h hh hh₁ x hx => ?_⟩
  obtain ⟨hE,hB,hD,hℓ,hDℓ⟩ := hBound h hh x hx
  obtain ⟨hJ,hT⟩ := correctionAdjointFactors_abs_le p h K M
    (by rwa [abs_of_pos hh]) hK (E h x) (B h x) (D h x) (ℓ h x) (Dℓ h x) hE hB hD hℓ hDℓ
  have hscale (a : ℝ) (ha : |a| ≤ C) : |h*a| ≤ C*h := by
    rw [abs_mul, abs_of_pos hh, mul_comm C h]
    exact mul_le_mul_of_nonneg_left ha hh.le
  exact ⟨fun i j => hscale _ ((hE i j).trans hKC),
    fun j => hscale _ ((hJ j).trans hJC), hscale _ (hT.trans hTC)⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_bound_physicalAdjointErrors
