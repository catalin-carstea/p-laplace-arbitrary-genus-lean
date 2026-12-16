import Proof.WolffPhysicalAdjointSmallness
import Proof.WolffAdaptedLogCovector

noncomputable section

open Function Matrix Set
open scoped Matrix ContDiff

namespace PLaplaceGenus.Wolff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Axis" => EuclideanSpace.single (𝕜 := ℝ)

/-- Zeroth and first chart jet control of the principal error, together
with the logarithmic weight bounds, gives all three physical adjoint
error arrays with the correct wavelength. -/
theorem exists_chartAdjointError_bound (p : ℝ)
    (B : ℝ → Plane → Mat₂) (ℓ : ℝ → Plane → Covector) (S : ℝ → Set Plane)
    {ε C L : ℝ} (hε : ε ≤ 1) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hB : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i j x, x ∈ S h → ∀ n ≤ 1,
      h^n * ‖iteratedFDeriv ℝ n (fun y => B h y i j - (1 : Mat₂) i j) x‖ ≤ C*h)
    (hℓ : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x ∈ S h, ∀ i,
      |ℓ h x i| ≤ L ∧ ∀ k : Fin 2, |h * fderiv ℝ (ℓ h · i) x (Axis k 1)| ≤ L) :
    let E (h : ℝ) (x : Plane) : Mat₂ := h⁻¹ • (B h x - 1)
    let DB (h : ℝ) (x : Plane) (k : Fin 2) : Mat₂ :=
      fun i j => fderiv ℝ (fun y => B h y i j) x (Axis k 1)
    let Dℓ (h : ℝ) (x : Plane) (k : Fin 2) : Covector :=
      fun i => fderiv ℝ (ℓ h · i) x (Axis k 1)
    ∃ J : ℝ, 0 ≤ J ∧ ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x ∈ S h,
      B h x - 1 = h • E h x ∧
      (∀ i j, |h * E h x i j| ≤ J*h) ∧
      (∀ j, |h * correctionAdjointDriftFactor p (E h x) (B h x) (DB h x) (ℓ h x) j| ≤ J*h) ∧
      |h * correctionAdjointMassFactor p h (E h x) (B h x) (DB h x) (ℓ h x) (Dℓ h x)| ≤ J*h := by
  intro E DB Dℓ
  let M := max C L
  have hCM : C ≤ M := le_max_left ..
  have hLM : L ≤ M := le_max_right ..
  let valid (h : ℝ) (x : Plane) := h ∈ Ioc (0 : ℝ) ε ∧ x ∈ S h
  have hBound (h : ℝ) (hh : 0 < h) (x : Plane) (hx : valid h x) :
      (∀ i j, |E h x i j| ≤ M) ∧ (∀ i j, |B h x i j| ≤ 1+C) ∧
      (∀ k i j, |DB h x k i j| ≤ M) ∧ (∀ i, |ℓ h x i| ≤ M) ∧
      (∀ k i, |h * Dℓ h x k i| ≤ M) := by
    obtain ⟨hhε,hx⟩ := hx
    have hh₁ : h ≤ 1 := hhε.2.trans hε
    have hB₀ (i j : Fin 2) : |B h x i j - (1 : Mat₂) i j| ≤ C*h := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        hB h hhε i j x hx 0 (by decide)
    refine ⟨?_,?_,?_,fun i => (hℓ h hhε x hx i).1.trans hLM,
      fun k i => ((hℓ h hhε x hx i).2 k).trans hLM⟩
    · intro i j
      change |h⁻¹ * (B h x i j - (1 : Mat₂) i j)| ≤ M
      rw [abs_mul, abs_inv, abs_of_pos hh, inv_mul_le_iff₀ hh]
      exact (hB₀ i j).trans ((mul_le_mul_of_nonneg_right hCM hh.le).trans_eq (mul_comm M h))
    · intro i j
      have hOne : |(1 : Mat₂) i j| ≤ 1 := by
        by_cases he : i = j <;> simp [Matrix.one_apply,he]
      calc
        _ = |(1 : Mat₂) i j + (B h x i j - (1 : Mat₂) i j)| := by ring_nf
        _ ≤ _ := (abs_add_le ..).trans (add_le_add hOne
          ((hB₀ i j).trans (by simpa using mul_le_mul_of_nonneg_left hh₁ hC)))
    · intro k i j
      have hi := hB h hhε i j x hx 1 le_rfl
      rw [pow_one, norm_iteratedFDeriv_one, fderiv_sub_const] at hi
      rw [mul_comm C h] at hi
      have hnorm := le_of_mul_le_mul_left hi hh
      exact ((by simpa using (fderiv ℝ (fun y => B h y i j) x).le_opNorm (Axis k 1) :
        |DB h x k i j| ≤ ‖fderiv ℝ (fun y => B h y i j) x‖).trans hnorm).trans hCM
  obtain ⟨J,hJ,hJbound⟩ := exists_uniform_bound_physicalAdjointErrors p M (1+C) (hL.trans hLM)
    E B DB ℓ Dℓ valid hBound
  refine ⟨J,hJ,fun h hh x hx => ⟨?_,hJbound h hh.1 (hh.2.trans hε) x ⟨hh,hx⟩⟩⟩
  change B h x - 1 = h • (h⁻¹ • (B h x - 1))
  rw [smul_smul, mul_inv_cancel₀ hh.1.ne', one_smul]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_chartAdjointError_bound
