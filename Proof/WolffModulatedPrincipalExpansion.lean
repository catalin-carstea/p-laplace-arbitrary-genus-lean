import Proof.WolffModulatedJointJacobian
import Proof.WolffRelativeProfileAnnulus
import Proof.WolffProfilePrincipalDifference
import Proof.WolffJointPrincipalCoefficient
import Proof.WolffSmoothFlux

noncomputable section

open Filter Function Matrix Set
open scoped ContDiff Matrix Topology

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "X" => (P × ℝ)

/-- The normalized linearization at the modulated approximate gradient
has a jointly smooth and periodic first-order wavelength expansion
throughout each compact slow window. -/
theorem exists_modulatedPrincipal_expansion {p : ℝ} (hp : 1 < p)
    (b θ : P → ℝ) (V : ℝ × X → ℝ) (Y : Fin 2 → P → P) (D : P → Mat₂)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (hD : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun q => D q i j))
    (hV₀ : V.curry 0 = modulatedLeadingProfile hp b θ)
    (hVper : ∀ h q, Periodic (fun s => V (h,q,s)) (period p))
    {K : Set P} (hK : IsCompact K) :
    let κ := Real.sqrt (p-1)
    let Q := modulatedAdaptedJointJacobian hp θ D
    let a := adaptedRelativeProfileCovector hp b θ V Y
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ × X → Mat₂,
      (∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun z => C z i j)) ∧
      (∀ h q, Periodic (fun s => C (h,q,s)) (period p)) ∧
      ∀ h ∈ Ioc (0 : ℝ) ε, ∀ q ∈ K, ∀ s,
        let z := (h,q,s)
        let A := euclideanJacobian (fderiv ℝ (radialPFlux p) (a z))
        0 < (Q z).det ∧ 1/2 ≤ ‖a z‖ ∧ ‖a z‖ ≤ 3/2 ∧
        (κ * (Q z).det)⁻¹ • (Q z * A * (Q z)ᵀ) - 1 = h • C z := by
  intro κ Q a
  have hκ : 0 < κ := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  have hDcont : Continuous D := continuous_pi fun i => continuous_pi fun j => (hD i j).continuous
  obtain ⟨ε₁,g,hε₁,hg,hgap⟩ := exists_det_gap_modulatedAdaptedJointJacobian hp θ D hK
    hDcont.continuousOn
  obtain ⟨ε₂,hε₂,hAnn⟩ := exists_relativeProfile_annulus hp b θ V Y hb hθ hV hY hV₀ hVper hK
  obtain ⟨J,hJ,hJread⟩ := @exists_smooth_radialPFlux_extension E _ _ _ p
    (r := 1/4) (by norm_num)
  let A (z : ℝ × X) := euclideanJacobian (fderiv ℝ J (a z))
  have hAc (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun z => A z i j) := by
    simp only [A, euclideanJacobian_apply_axis]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (((hJ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp
        (contDiff_adaptedRelativeProfileCovector hp b θ V Y hb hθ hV hY)).clm_apply contDiff_const)
  have hAp (h : ℝ) (q : P) : Periodic (fun s => A (h,q,s)) (period p) := by
    intro s
    have ha : a (h,q,s + period p) = a (h,q,s) :=
      periodic_adaptedRelativeProfileCovector hp b θ V Y hVper h q s
    exact congrArg (fun v => euclideanJacobian (fderiv ℝ J v)) ha
  have hQ₀ (q : P) (s : ℝ) : Q (0,q,s) = adaptedLeadingJacobian p (phase hp (s+θ q)) := by
    simp [Q, modulatedAdaptedJointJacobian]
  have hA₀ (q : P) (s : ℝ) : A (0,q,s) = adaptedPrincipal p (phase hp (s+θ q)) := by
    change euclideanJacobian (fderiv ℝ J (adaptedRelativeProfileCovector hp b θ V Y (0,q,s))) = _
    rw [adaptedRelativeProfileCovector_zero hp b θ V Y hb hθ hV₀]
    change euclideanJacobian (fderiv ℝ J (unitFastProfileVector hp (s+θ q))) = _
    have h := hJread (unitFastProfileVector hp (s+θ q)) (by
      rw [norm_unitFastProfileVector]
      norm_num)
    rw [h.fderiv_eq, jacobian_radialPFlux_unitFastProfileVector]
  let r := κ * min g (κ / max 1 (p-1))
  have hr : 0 < r := mul_pos hκ (lt_min hg (adaptedLeadingJacobian_det_lower hp 0).1)
  have h₀gap (q : P) (s : ℝ) : r ≤ ‖κ * (Q (0,q,s)).det‖ := by
    rw [hQ₀, Real.norm_eq_abs, abs_mul, abs_of_pos hκ]
    apply mul_le_mul_of_nonneg_left _ hκ.le
    exact (min_le_right _ _).trans ((adaptedLeadingJacobian_det_lower hp _).2.trans (le_abs_self _))
  obtain ⟨C,hC,hCp,hRead⟩ := exists_smooth_periodic_normalizedPrincipal_difference Q A κ hr
    (contDiff_modulatedAdaptedJointJacobian hp θ hθ D hD) hAc
    (periodic_modulatedAdaptedJointJacobian hp θ D) hAp h₀gap
    (fun q s => by rw [hQ₀,hA₀]; exact adaptedLeadingJacobian_congr hp _)
  refine ⟨min ε₁ ε₂,lt_min hε₁ hε₂,C,hC,hCp,fun h hh q hq s => ?_⟩
  have hd : g ≤ (Q (h,q,s)).det :=
    hgap h ⟨hh.1,hh.2.trans (min_le_left _ _)⟩ q hq s
  obtain ⟨hl,hu⟩ := hAnn h ⟨hh.1.le,hh.2.trans (min_le_right _ _)⟩ q hq s
  have hpGap : r ≤ ‖κ * (Q (h,q,s)).det‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hκ]
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hd.trans (le_abs_self _))) hκ.le
  have he : A (h,q,s) = euclideanJacobian (fderiv ℝ (radialPFlux p) (a (h,q,s))) := by
    change euclideanJacobian (fderiv ℝ J (a (h,q,s))) = _
    rw [(hJread _ ((by norm_num : (1:ℝ)/4 < 1/2).trans_le hl)).fderiv_eq]
  refine ⟨hg.trans_le hd,hl,hu,?_⟩
  rw [← he]
  exact hRead h q s hpGap

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_modulatedPrincipal_expansion
