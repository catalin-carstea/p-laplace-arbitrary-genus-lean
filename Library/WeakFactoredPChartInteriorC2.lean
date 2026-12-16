import WeakQuasilinearSchauder
import FactoredFluxCoercive
import WeakNaturalGradientHolder
import OffCriticalNaturalGradient

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped NNReal ENNReal ContDiff Gradient Distributions InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev M := E →L[ℝ] E
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 8000000 in
/-- Upgrade the actual C¹ potential of a weak factored chart equation
on a subball with nonvanishing gradient. The Beltrami inequality is for
the weak natural-gradient jet of the same potential. -/
theorem contDiffOn_two_and_holder_gradientDerivative_of_weak_factored_pChartFlux_offCritical
    {W : Opens E} {p : ℝ} (hp : 1 < p)
    {L : E → M} (hL : ContDiffOn ℝ 2 L W)
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u W)
    (hweak : ∀ φ : 𝓓(W, ℝ), ∫ x in (W : Set E), fderiv ℝ (φ : E → ℝ) x
      (factoredGradientFlux (p - 2) (L x) (∇ u x)) = 0)
    {D : E → M} {k d : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1) (hd : 0 ≤ d)
    (hD : HasWeakFDerivOn Vol W (radialGradientPower ((p - 2) / 2) ∘ ∇ u) D)
    (hN : MemLp (radialGradientPower ((p - 2) / 2) ∘ ∇ u) 2 ((Vol).restrict (W : Set E)))
    (hDLp : MemLp D 2 ((Vol).restrict (W : Set E)))
    (hI : ∀ᵐ x ∂(Vol).restrict (W : Set E), ‖chartDerivativeBarZ (D x)‖ ≤
      k * ‖chartDerivativeZ (D x)‖ + d * ‖conjugateChartIso (radialGradientPower ((p - 2) / 2) (∇ u x))‖)
    {z : E} {r : ℝ} (hr : 0 < r) (hBall : closedBall z r ⊆ W)
    (hNonzero : ∀ x ∈ closedBall z (r / 4), ∇ u x ≠ 0)
    {m : ℝ} (hm : 0 < m)
    (hLower : ∀ x ∈ closedBall z (r / 4), ∀ v : E, m * ‖v‖ ≤ ‖L x v‖) :
    ContDiffOn ℝ 2 u (ball z (r / 8)) ∧
      ∃ α C : ℝ≥0, 0 < α ∧ α < 1 ∧ HolderOnWith C α (fderiv ℝ (∇ u)) (ball z (r / 8)) := by
  let K := closedBall z (r / 4)
  let Ω : Opens E := ⟨ball z (r / 4), isOpen_ball⟩
  let V : Opens E := ⟨ball z (r / 8), isOpen_ball⟩
  let s := (p - 2) / 2
  let N := radialGradientPower s ∘ ∇ u
  have hs : -1 < s := by dsimp [s]; linarith
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKne : K.Nonempty := ⟨z, mem_closedBall_self (by linarith)⟩
  have hKW : K ⊆ W := (closedBall_subset_closedBall (by linarith)).trans hBall
  have hΩK : (Ω : Set E) ⊆ K := ball_subset_closedBall
  have hΩW : Ω ≤ W := hΩK.trans hKW
  have hV : V ≤ Ω := ball_subset_ball (by linarith)
  have hRV : thickening (r / 8) (V : Set E) ⊆ Ω := by
    change thickening (r / 8) (ball z (r / 8)) ⊆ ball z (r / 4)
    exact (thickening_ball z _ _).trans (ball_subset_ball (by linarith))
  have ha : ContinuousOn (∇ u) W :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen W.isOpen le_rfl)
  have hNc : ContinuousOn N W := (continuous_radialGradientPower hs).comp_continuousOn ha
  obtain ⟨α, C, hα, hα₁, hNH⟩ := exists_holderOnWith_of_weakNaturalGradient_beltrami
    hD hN hDLp hNc hk hk₁ hd hI hr hBall
  have hNK : N '' K ⊆ ({0}ᶜ : Set E) := by
    rintro w ⟨x, hx, rfl⟩
    change ‖∇ u x‖ ^ s • ∇ u x ≠ 0
    exact smul_ne_zero (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hNonzero x hx)) _).ne'
      (hNonzero x hx)
  obtain ⟨C', hNH'⟩ := exists_holderOnWith_comp_contDiffOn_compact
    (hK.image_of_continuousOn (hNc.mono hKW)) isOpen_compl_singleton hNK hNH
    (show MapsTo N K (N '' K) from fun x hx => ⟨x, hx, rfl⟩)
    (contDiffOn_radialGradientPower_ne_zero (n := 1) ((s + 1)⁻¹ - 1))
  have haH : HolderOnWith C' α (∇ u) K :=
    holderOnWith_congr_eqOn hNH' fun x _ => (radialGradientPower_inverse hs (∇ u x)).symm
  obtain ⟨haD, ha₂⟩ := hasWeakFDerivOn_raw_gradient_offCritical hK hΩK hKW hs ha hNonzero hD hDLp
  let G := fun w : M × E => factoredGradientFlux (p - 2) w.1 w.2
  let S := {w : M × E | w.1 w.2 ≠ 0}
  have hS : IsOpen S := isOpen_ne_fun (continuous_fst.clm_apply continuous_snd) continuous_const
  have hMaps : MapsTo (fun x => (L x, ∇ u x)) K S := by
    intro x hx
    change L x (∇ u x) ≠ 0
    apply norm_pos_iff.mp
    exact (mul_pos hm (norm_pos_iff.mpr (hNonzero x hx))).trans_le (hLower x hx _)
  have hcoercive := exists_factoredGradientFlux_fderiv_quadratic_lower_of_compact hK hKne
    (hL.continuousOn.mono hKW) (ha.mono hKW) (by linarith : -1 < p - 2)
    (fun x hx => hMaps hx) hm hLower
  have hweakΩ (φ : 𝓓(Ω, ℝ)) : (∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (G (L x, ∇ u x))) = 0 := by
    let ψ : 𝓓(W, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩW⟩
    let g := fun x => fderiv ℝ (φ : E → ℝ) x (G (L x, ∇ u x))
    have hg (x : E) (hx : x ∉ (Ω : Set E)) : g x = 0 := by
      unfold g
      rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (φ.tsupport_subset hh)), zero_apply]
    have h := hweak ψ
    change (∫ x in (W : Set E), g x) = 0 at h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hg x (fun hh => hx (hΩW hh)))] at h
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hg).trans h
  obtain ⟨_, hkDL⟩ := exists_holderOnWith_of_contDiffOn_compact hα₁.le hK W.isOpen hKW
    (hL.fderiv_of_isOpen W.isOpen (by norm_num) : ContDiffOn ℝ 1 (fderiv ℝ L) W)
  obtain ⟨hu₂, k₂, hk₂⟩ := contDiffOn_two_and_holder_gradientDerivative_of_weak_quasilinear_flux
    hK hΩK hKW hV (by linarith) hRV hα hα₁ (hL.of_le (by norm_num)) hkDL
    hu haH haD ha₂ hS (contDiffOn_factoredGradientFlux_off_zero p) hMaps hcoercive hweakΩ
  exact ⟨hu₂, α, k₂, hα, hα₁, hk₂⟩

theorem contDiffOn_two_of_weak_factored_pChartFlux_offCritical
    {W : Opens E} {p : ℝ} (hp : 1 < p)
    {L : E → M} (hL : ContDiffOn ℝ 2 L W)
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u W)
    (hweak : ∀ φ : 𝓓(W, ℝ), ∫ x in (W : Set E), fderiv ℝ (φ : E → ℝ) x
      (factoredGradientFlux (p - 2) (L x) (∇ u x)) = 0)
    {D : E → M} {k d : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1) (hd : 0 ≤ d)
    (hD : HasWeakFDerivOn Vol W (radialGradientPower ((p - 2) / 2) ∘ ∇ u) D)
    (hN : MemLp (radialGradientPower ((p - 2) / 2) ∘ ∇ u) 2 ((Vol).restrict (W : Set E)))
    (hDLp : MemLp D 2 ((Vol).restrict (W : Set E)))
    (hI : ∀ᵐ x ∂(Vol).restrict (W : Set E), ‖chartDerivativeBarZ (D x)‖ ≤
      k * ‖chartDerivativeZ (D x)‖ + d * ‖conjugateChartIso (radialGradientPower ((p - 2) / 2) (∇ u x))‖)
    {z : E} {r : ℝ} (hr : 0 < r) (hBall : closedBall z r ⊆ W)
    (hNonzero : ∀ x ∈ closedBall z (r / 4), ∇ u x ≠ 0)
    {m : ℝ} (hm : 0 < m)
    (hLower : ∀ x ∈ closedBall z (r / 4), ∀ v : E, m * ‖v‖ ≤ ‖L x v‖) :
    ContDiffOn ℝ 2 u (ball z (r / 8)) := by
  exact (contDiffOn_two_and_holder_gradientDerivative_of_weak_factored_pChartFlux_offCritical hp hL hu hweak
    hk hk₁ hd hD hN hDLp hI hr hBall hNonzero hm hLower).1

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_two_and_holder_gradientDerivative_of_weak_factored_pChartFlux_offCritical
