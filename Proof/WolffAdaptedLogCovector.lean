import Proof.WolffLogWeightChartJets
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open Function Set
open scoped ContDiff

namespace PLaplaceGenus.Wolff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Axis" => EuclideanSpace.single (𝕜 := ℝ)

/-- The logarithmic conductivity differential and its scaled chart
derivative have uniform entry bounds on a compact slow window. -/
theorem exists_adaptedLogCovector_bounds
    (L : Plane → ℝ) (hL : ContDiff ℝ (⊤ : ℕ∞) L)
    {K : Set Plane} (hK : IsCompact K)
    (β : ℝ → Plane → Plane) (S : ℝ → Set Plane)
    {ε A : ℝ} (hε : ε ≤ 1) (hA : 1 ≤ A)
    (hS : ∀ h ∈ Ioc (0 : ℝ) ε, IsOpen (S h))
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ContDiffOn ℝ 3 (β h) (S h) ∧
      MapsTo (β h) (S h) K ∧ ∀ x ∈ S h,
        ‖iteratedFDeriv ℝ 1 (β h) x‖ ≤ A ∧ h * ‖iteratedFDeriv ℝ 2 (β h) x‖ ≤ A) :
    let ℓ (h : ℝ) (x : Plane) (i : Fin 2) := fderiv ℝ (L ∘ β h) x (Axis i 1)
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x ∈ S h, ∀ i,
      |ℓ h x i| ≤ B ∧ ∀ k : Fin 2, |h * fderiv ℝ (ℓ h · i) x (Axis k 1)| ≤ B := by
  intro ℓ
  have hL₁ : Continuous (iteratedFDeriv ℝ 1 L) := hL.continuous_iteratedFDeriv (by simp)
  have hL₂ : Continuous (iteratedFDeriv ℝ 2 L) :=
    hL.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
  have hL₃ : ContDiff ℝ 3 L := hL.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨N₁,hN₁⟩ := hK.exists_bound_of_continuousOn hL₁.continuousOn
  obtain ⟨N₂,hN₂⟩ := hK.exists_bound_of_continuousOn hL₂.continuousOn
  let N := max 0 (max N₁ N₂)
  have hN : 0 ≤ N := le_max_left ..
  refine ⟨N * (A + A^2),by positivity,fun h hh x hx i => ?_⟩
  obtain ⟨hβsmooth,hβmap,hβbounds⟩ := hβ h hh
  have hNx₁ : ‖iteratedFDeriv ℝ 1 L (β h x)‖ ≤ N :=
    (hN₁ _ (hβmap hx)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hNx₂ : ‖iteratedFDeriv ℝ 2 L (β h x)‖ ≤ N :=
    (hN₂ _ (hβmap hx)).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨h1,h2⟩ := inverseChart_logWeightJet_bounds hβsmooth
    hL₃.contDiffOn (hS h hh) isOpen_univ (fun _ _ => mem_univ _) hx
    hh.1 (hh.2.trans hε) hN (hβbounds x hx).1 (hβbounds x hx).2 hNx₁ hNx₂
  have he : |ℓ h x i| ≤ ‖fderiv ℝ (L ∘ β h) x‖ := by
    simpa [ℓ] using (fderiv ℝ (L ∘ β h) x).le_opNorm (Axis i 1)
  refine ⟨(he.trans h1).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg A)) hN),fun k => ?_⟩
  let G := fderiv ℝ (L ∘ β h)
  have hG : DifferentiableAt ℝ G x := by
    have hLβ : ContDiffAt ℝ 3 (L ∘ β h) x :=
      hL₃.contDiffAt.comp x (hβsmooth.contDiffAt ((hS h hh).mem_nhds hx))
    exact (hLβ.fderiv_right (m := (1 : ℕ∞ω)) (by decide)).differentiableAt one_ne_zero
  have hjet : fderiv ℝ (ℓ h · i) x (Axis k 1) = fderiv ℝ G x (Axis k 1) (Axis i 1) := by
    let ev := ContinuousLinearMap.apply ℝ ℝ (Axis i 1)
    have h := ev.hasFDerivAt.comp x hG.hasFDerivAt
    exact congrArg (fun F : Plane →L[ℝ] ℝ => F (Axis k 1)) h.fderiv
  rw [abs_mul, abs_of_pos hh.1, hjet]
  apply (mul_le_mul_of_nonneg_left ?_ hh.1.le).trans h2
  have ha := (fderiv ℝ G x (Axis k 1)).le_opNorm (Axis i 1)
  have hb := (fderiv ℝ G x).le_opNorm (Axis k 1)
  exact (by simpa using ha : |fderiv ℝ G x (Axis k 1) (Axis i 1)| ≤
    ‖fderiv ℝ G x (Axis k 1)‖).trans (by simpa using hb)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_adaptedLogCovector_bounds
