import Proof.WolffAdaptedCoordinateHomeomorph
import Proof.WolffEuclideanModulatedAdaptation
import Proof.WolffSmallSmoothModulation

noncomputable section

open Function Set
open scoped ContDiff NNReal Topology

namespace PLaplaceGenus.Wolff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compactly supported slow modulation preserves a global smooth adapted
coordinate homeomorphism for all sufficiently small positive wavelengths. -/
theorem exists_parametricModulatedAdaptation_homeomorph {p : ℝ} (hp : 1 < p)
    (b θ : ℝ × Plane → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) {K : Set Plane} (hK : IsCompact K)
    (hsupp : ∀ h ∈ Icc (0 : ℝ) 1, ∀ q ∉ K, b (h,q) = 0 ∧ θ (h,q) = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ h ∈ Ioc (0 : ℝ) ε,
      ∃ e : Plane ≃ₜ Plane, (∀ q, e q = euclideanModulatedAdaptation hp h (b.curry h) (θ.curry h) q) ∧
        ContDiff ℝ (⊤ : ℕ∞) (e : Plane → Plane) ∧ ContDiff ℝ (⊤ : ℕ∞) (e.symm : Plane → Plane) := by
  let L : Plane ≃L[ℝ] (Fin 2 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  let m (z : ℝ × Plane) : Plane := L.symm ![b z, θ z]
  have hm : ContDiff ℝ (⊤ : ℕ∞) m := L.symm.contDiff.comp (contDiff_pi.mpr fun i => by
    fin_cases i
    · exact hb
    · exact hθ)
  let I : Plane →L[ℝ] ℝ × Plane := (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)
  have hread (h : ℝ) (q : Plane) :
      fderiv ℝ (m.curry h) q = (fderiv ℝ m (h,q)).comp I := by
    have hembed : HasFDerivAt (fun x : Plane => (h,x)) I q :=
      (hasFDerivAt_const h q).prodMk (hasFDerivAt_id q)
    exact ((hm.differentiable (by simp) (h,q)).hasFDerivAt.comp q hembed).fderiv
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn
    (hm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.continuousOn
  let C : ℝ≥0 := Real.toNNReal (max 1 (B * ‖I‖))
  have hC : (C : ℝ) = max 1 (B * ‖I‖) := Real.coe_toNNReal _ (zero_le_one.trans (le_max_left ..))
  have hC₀ : 0 < (C : ℝ) := zero_lt_one.trans_le (hC.symm ▸ le_max_left ..)
  have hbound (h : ℝ) (hh : h ∈ Icc (0 : ℝ) 1) (q : Plane) : ‖fderiv ℝ (m.curry h) q‖₊ ≤ C := by
    change ‖fderiv ℝ (m.curry h) q‖ ≤ (C : ℝ)
    rw [hC]
    by_cases hq : q ∈ K
    · rw [hread]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_right (hB (h,q) ⟨hh,hq⟩) (norm_nonneg _)).trans (le_max_right ..))
    · have hzero : m.curry h =ᶠ[𝓝 q] (fun _ => 0) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hq] with x hx
        obtain ⟨hbx,hθx⟩ := hsupp h hh x hx
        have he : (![b (h,x), θ (h,x)] : Covector) = 0 := by
          ext i
          fin_cases i <;> simp [hbx,hθx]
        change L.symm ![b (h,x), θ (h,x)] = 0
        rw [he,map_zero]
      rw [hzero.fderiv_eq]
      change ‖fderiv ℝ (0 : Plane → Plane) q‖ ≤ _
      simp only [fderiv_zero, Pi.zero_apply, norm_zero]
      exact zero_le_one.trans (le_max_left ..)
  refine ⟨min (1/(2*C)) 1,lt_min (by positivity) zero_lt_one,min_le_right ..,fun h hh => ?_⟩
  have hh₁ : h ∈ Icc (0 : ℝ) 1 := ⟨hh.1.le,hh.2.trans (min_le_right ..)⟩
  have hmh : ContDiff ℝ (⊤ : ℕ∞) (m.curry h) :=
    hm.comp (contDiff_const.prodMk contDiff_id)
  have hsmall : ‖h‖₊ * C < 1 := by
    change ‖h‖ * (C : ℝ) < 1
    rw [Real.norm_of_nonneg hh.1.le]
    have he : 1 / (2 * (C : ℝ)) * C = 1/2 := by field_simp
    exact (mul_le_mul_of_nonneg_right (hh.2.trans (min_le_left ..)) hC₀.le).trans_lt (he ▸ (by norm_num : (1:ℝ)/2 < 1))
  obtain ⟨e,he,heinv⟩ := exists_smoothModulation_homeomorph (m.curry h) hmh (hbound h hh₁) hsmall
  let e₀ : Plane ≃ₜ Plane :=
    (L.toHomeomorph.trans (adaptedCoordinateHomeomorph hp hh.1.ne')).trans L.symm.toHomeomorph
  have he₀ : ContDiff ℝ (⊤ : ℕ∞) (e₀ : Plane → Plane) := by
    change ContDiff ℝ (⊤ : ℕ∞) (L.symm ∘ adaptedCoordinates hp h ∘ L)
    exact L.symm.contDiff.comp ((contDiff_adaptedCoordinates hp h).comp L.contDiff)
  have he₀inv : ContDiff ℝ (⊤ : ℕ∞) (e₀.symm : Plane → Plane) := by
    change ContDiff ℝ (⊤ : ℕ∞) (L.symm ∘ inverseAdaptedCoordinates hp h ∘ L)
    exact L.symm.contDiff.comp ((contDiff_inverseAdaptedCoordinates hp h).comp L.contDiff)
  have heF : ContDiff ℝ (⊤ : ℕ∞) e := by
    rw [show (e : Plane → Plane) = fun x => x + h • m (h,x) from funext he]
    exact contDiff_id.add (contDiff_const (c := h) |>.smul hmh)
  have hModulation (q : Plane) :
      L (e q) = WithLp.ofLp q + h • (![b (h,q), θ (h,q)] : Covector) := by
    have hEq := congrArg L (he q)
    rw [map_add,map_smul] at hEq
    have hM : L (m.curry h q) = (![b (h,q), θ (h,q)] : Covector) := L.apply_symm_apply _
    rw [hM] at hEq
    exact hEq
  let homeo := e.trans e₀
  have hValue (q : Plane) : homeo q = euclideanModulatedAdaptation hp h (b.curry h) (θ.curry h) q := by
    change L.symm (adaptedCoordinates hp h (L (e q))) =
      L.symm (adaptedCoordinates hp h (WithLp.ofLp q + h • (![b (h,q), θ (h,q)] : Covector)))
    exact congrArg (fun z => L.symm (adaptedCoordinates hp h z)) (hModulation q)
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (homeo : Plane → Plane) := by
    change ContDiff ℝ (⊤ : ℕ∞) ((e₀ : Plane → Plane) ∘ (e : Plane → Plane))
    exact he₀.comp heF
  have hInverse : ContDiff ℝ (⊤ : ℕ∞) (homeo.symm : Plane → Plane) := by
    change ContDiff ℝ (⊤ : ℕ∞) ((e.symm : Plane → Plane) ∘ (e₀.symm : Plane → Plane))
    exact heinv.comp he₀inv
  exact ⟨homeo,hValue,hSmooth,hInverse⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_parametricModulatedAdaptation_homeomorph
