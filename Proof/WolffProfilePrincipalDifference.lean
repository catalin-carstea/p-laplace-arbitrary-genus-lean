import Proof.WolffAdaptedRelativeProfile
import Proof.WolffUnitProfileFlux

noncomputable section

open Filter Function Matrix
open scoped ContDiff Topology Matrix

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "X" => (P × ℝ)

theorem euclideanJacobian_apply_axis (A : E →L[ℝ] E) (i j : Fin 2) :
    euclideanJacobian A i j = (A (EuclideanSpace.single j 1)) i := by
  simp [euclideanJacobian, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

/-- Componentwise smooth factor of \(h\) in the Jacobian of the
physical flux at the adapted approximate solution. -/
theorem exists_profilePrincipal_difference {p : ℝ} (hp : 1 < p)
    (b θ : P → ℝ) (V : ℝ × X → ℝ) (Y : Fin 2 → P → P) (J : E → E)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (hJ₀ : ∀ s, J =ᶠ[𝓝 (unitFastProfileVector hp s)] radialPFlux p)
    (hV₀ : V.curry 0 = modulatedLeadingProfile hp b θ) :
    let A (z : ℝ × X) := euclideanJacobian (fderiv ℝ J (adaptedRelativeProfileCovector hp b θ V Y z))
    ∃ C : ℝ × X → Mat₂, (∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun z => C z i j)) ∧
      ∀ h q s, A (h,q,s) - adaptedPrincipal p (phase hp (s+θ q)) = h • C (h,q,s) := by
  intro A
  have hF := contDiff_adaptedRelativeProfileCovector hp b θ V Y hb hθ hV hY
  have hSmooth (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun z => A z i j) := by
    simp only [A,euclideanJacobian_apply_axis]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (((hJ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp hF).clm_apply contDiff_const)
  have hLead (q : P) (s : ℝ) : A (0,q,s) = adaptedPrincipal p (phase hp (s+θ q)) := by
    change euclideanJacobian (fderiv ℝ J (adaptedRelativeProfileCovector hp b θ V Y (0,q,s))) = _
    rw [adaptedRelativeProfileCovector_zero hp b θ V Y hb hθ hV₀]
    change euclideanJacobian (fderiv ℝ J (unitFastProfileVector hp (s+θ q))) = _
    rw [(hJ₀ (s+θ q)).fderiv_eq, jacobian_radialPFlux_unitFastProfileVector]
  have hk (i j : Fin 2) : ∃ c : ℝ × X → ℝ, ContDiff ℝ (⊤ : ℕ∞) c ∧ ∀ h x,
      A (h,x) i j = A (0,x) i j + h * c (h,x) := by
    obtain ⟨c,hc,he⟩ := exists_joint_wavelength_taylor_expansion _ (hSmooth i j) 0
    refine ⟨c,hc,fun h x => ?_⟩
    have ht := he h x
    simpa only [jointWavelengthTaylor, Finset.sum_range_one, iteratedDeriv_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, one_mul, div_one, Nat.zero_add, pow_one] using ht
  choose C hC he using hk
  refine ⟨fun z i j => C i j z,hC,fun h q s => ?_⟩
  apply Matrix.ext
  intro i j
  change A (h,q,s) i j - adaptedPrincipal p (phase hp (s+θ q)) i j = h * C i j (h,q,s)
  rw [← hLead, he i j]
  ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_profilePrincipal_difference
