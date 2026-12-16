import WolffC4DirectionalAssembly

noncomputable section

set_option maxHeartbeats 2100000

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Ordered constant-direction derivatives, with the outer derivative
listed first. -/
def directionalWordRead {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    List Plane → (Plane → F) → Plane → F
  | [], f => f
  | v :: vs, f => fun x => fderiv ℝ (directionalWordRead vs f) x v

theorem contDiffOn_directionalWordRead
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens Plane}
    {f : Plane → F} (vs : List Plane) (m : ℕ)
    (hf : ContDiffOn ℝ (vs.length + m : ℕ) f Ω) :
    ContDiffOn ℝ (m : ℕ∞ω) (directionalWordRead vs f) Ω := by
  induction vs generalizing m with
  | nil => simpa only [List.length_nil, Nat.zero_add, directionalWordRead] using hf
  | cons v vs ih =>
    have hf' : ContDiffOn ℝ (vs.length + (m + 1) : ℕ) f Ω := by
      convert hf using 1
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ac_rfl
    have h := ih (m + 1) hf'
    exact (h.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const

/-- Every ordered derivative justified by the current flux regularity
inherits the exact tested equation. -/
theorem directionalWordRead_flux_tests_eq_zero
    {Ω : Opens Plane} (vs : List Plane) (J : Plane → Plane)
    (hJ : ContDiffOn ℝ (vs.length : ℕ∞ω) J Ω)
    (hWeak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set Plane), fderiv ℝ (φ : Plane → ℝ) x (J x) = 0) :
    ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set Plane), fderiv ℝ (φ : Plane → ℝ) x
      (directionalWordRead vs J x) = 0 := by
  induction vs with
  | nil => exact hWeak
  | cons v vs ih =>
    have hLo : ContDiffOn ℝ (vs.length : ℕ∞ω) J Ω := hJ.of_le (by simp)
    have hHigh : ContDiffOn ℝ (vs.length + 1 : ℕ) J Ω := hJ
    intro φ
    exact integral_weakFlux_derivative_test_eq_zero b
      ((contDiffOn_directionalWordRead vs 1 hHigh).hasWeakFDerivOn_fderiv
        (μ := (volume : Measure Plane))) (ih hLo) v φ

/-- For every finite word the differentiated gradient is the gradient
of the differentiated potential, using only successive second-derivative
symmetry on the open chart. -/
theorem directionalWordRead_gradient_eq
    {Ω : Opens Plane} (vs : List Plane) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ (vs.length + 1 : ℕ) u Ω) :
    EqOn (directionalWordRead vs (∇ u)) (∇ (directionalWordRead vs u)) Ω := by
  induction vs with
  | nil => exact fun _ _ => rfl
  | cons v vs ih =>
    have hLo : ContDiffOn ℝ (vs.length + 1 : ℕ) u Ω := hu.of_le (by simp [List.length_cons])
    have hHi : ContDiffOn ℝ (vs.length + 2 : ℕ) u Ω := by
      simpa only [List.length_cons, Nat.add_assoc] using hu
    have hTwo := contDiffOn_directionalWordRead vs 2 hHi
    intro x hx
    have hE := (ih hLo).eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx)
    change fderiv ℝ (directionalWordRead vs (∇ u)) x v = _
    rw [hE.fderiv_eq]
    exact (gradient_directional_fderiv_eq hTwo v hx).symm

/-- Reading every highest derivative in the fixed directions suffices
to verify a higher derivative gain on the entire original scalar. -/
theorem contDiffOn_add_of_directionalWordReads
    {Ω : Opens Plane} {u : Plane → ℝ} (k m : ℕ)
    (hu : ContDiffOn ℝ (k + 1 : ℕ) u Ω)
    (hV : ∀ vs : List (Fin 2), vs.length = k →
      ContDiffOn ℝ (m : ℕ∞ω) (directionalWordRead (vs.map b) u) Ω) :
    ContDiffOn ℝ (k + m : ℕ) u Ω := by
  induction k generalizing m with
  | zero =>
    simpa only [List.map_nil, directionalWordRead, Nat.zero_add] using hV [] rfl
  | succ k ih =>
    have hu' : ContDiffOn ℝ (k + 1 : ℕ) u Ω := hu.of_le (by norm_cast; omega)
    have hLift (vs : List (Fin 2)) (hvs : vs.length = k) :
        ContDiffOn ℝ (m + 1 : ℕ) (directionalWordRead (vs.map b) u) Ω := by
      apply contDiffOn_succ_of_basisFDeriv
      · have hOld := contDiffOn_directionalWordRead (vs.map b) 1
          (by simpa [List.length_map, hvs] using hu')
        exact hOld.differentiableOn (by decide)
      · intro i
        have hv₀ := hV (i :: vs) (by simp [hvs])
        exact hv₀
    have hg := ih (m + 1) hu' hLift
    convert hg using 1
    simp only [Nat.cast_add, Nat.cast_succ]
    ac_rfl

#print axioms contDiffOn_directionalWordRead
#print axioms directionalWordRead_flux_tests_eq_zero
#print axioms directionalWordRead_gradient_eq
#print axioms contDiffOn_add_of_directionalWordReads
end PLaplaceGenus.Wolff
