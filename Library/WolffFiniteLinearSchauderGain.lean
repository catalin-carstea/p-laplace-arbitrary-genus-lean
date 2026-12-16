import WolffLinearDivergenceHolderRead
import HolderDerivativeComposition

noncomputable section

set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set MeasureTheory TopologicalSpace TauCeti TauCeti.PDE Matrix Metric
open scoped ContDiff Topology Distributions Gradient ENNReal NNReal InnerProductSpace Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "L" => E →L[ℝ] E

/-- A finite family of Hölder gradient reads provides the Hölder
differential of its joint scalar read. -/
theorem exists_holder_fderiv_finiteScalarFamily
    {τ : Type*} [Fintype τ] {Ω : Opens E} {K : Set E} (hK : K ⊆ Ω)
    {α : ℝ≥0} (v : τ → E → ℝ) (hv : ∀ i, ContDiffOn ℝ 1 (v i) Ω)
    (hGrad : ∀ i, ∃ C : ℝ≥0, HolderOnWith C α (∇ (v i)) K) :
    ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ fun x i => v i x) K := by
  classical
  choose C hC using hGrad
  let T : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let D := fun (x : E) (i : τ) => fderiv ℝ (v i) x
  have hD (i : τ) : HolderOnWith (‖T‖₊ * C i) α (fun x => D x i) K := by
    refine holderOnWith_congr_eqOn ?_ (fun x _ => (toDual_gradient (f := v i) (x := x)).symm)
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    have hLip := T.lipschitzWith.dist_le_mul (∇ (v i) x) (∇ (v i) y)
    exact hLip.trans (by
      rw [NNReal.coe_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hC i).dist_le hx hy) (norm_nonneg _))
  let c (i : τ) := ‖T‖₊ * C i
  let C₀ := ∑ i, c i
  have hDi (x : E) (hx : x ∈ K) :
      fderiv ℝ (fun x i => v i x) x = ContinuousLinearMap.pi (D x) := by
    exact fderiv_pi (fun i => ((hv i x (hK hx)).differentiableWithinAt (by decide)).differentiableAt
      (Ω.isOpen.mem_nhds (hK hx)))
  refine ⟨C₀, HolderOnWith.of_dist_le (fun x hx y hy => ?_)⟩
  rw [hDi x hx, hDi y hy, dist_eq_norm]
  have hEq : ContinuousLinearMap.pi (D x) - ContinuousLinearMap.pi (D y) =
      ContinuousLinearMap.pi (fun i => D x i - D y i) := by
    ext w
    rfl
  rw [hEq]
  refine ContinuousLinearMap.norm_pi_le_of_le (fun i => ?_) (by positivity)
  have hh := (hD i).dist_le hx hy
  rw [dist_eq_norm] at hh
  have hci : c i ≤ C₀ := Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ i)
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hci) (by positivity))

/-- A finite family of differentiated linear divergence equations gains
one derivative when each source is a smooth function of the lower data
and of the same family of potentials. The Hölder gradient estimate
supplies the Hölder differential of the whole source before the
linear C² Schauder step. -/
theorem contDiffOn_two_family_of_linearDivergence_structuredSources
    {τ X : Type*} [Fintype τ] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {W : Opens E} {z : E} {r : ℝ} (hr : 0 < r) (hW : closedBall z (4 * r) ⊆ W)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    {A : E → L} {lo hi : ℝ}
    (hEll : UniformlyEllipticOn (closedBall z (4 * r)) (linearDivergenceMatrix ∘ A) lo hi)
    (hA : ContDiffOn ℝ 2 A W)
    {a : E → X} (ha : ContDiffOn ℝ 2 a W)
    (v : τ → E → ℝ) (hv : ∀ i, ContDiffOn ℝ 1 (v i) W)
    (Ψ : τ → X × (τ → ℝ) → E)
    {S : Set (X × (τ → ℝ))} (hS : IsOpen S)
    (hΨ : ∀ i, ContDiffOn ℝ 2 (Ψ i) S)
    (hMaps : MapsTo (fun x => (a x, fun i => v i x)) W S)
    (hTest : ∀ i (φ : 𝓓(W, ℝ)), ∫ x in (W : Set E),
      fderiv ℝ (φ : E → ℝ) x (A x (∇ (v i) x) - Ψ i (a x, fun j => v j x)) = 0) :
    ∀ i, ContDiffOn ℝ 2 (v i) (ball z (r / 8)) := by
  let K := closedBall z r
  let Ω : Opens E := ⟨ball z (r / 2), isOpen_ball⟩
  let U : Opens E := ⟨ball z (r / 4), isOpen_ball⟩
  let V : Opens E := ⟨ball z (r / 8), isOpen_ball⟩
  have hUΩ : U ≤ Ω := ball_subset_ball (by linarith)
  have hVU : V ≤ U := ball_subset_ball (by linarith)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hK₀ : K ⊆ closedBall z (4 * r) := closedBall_subset_closedBall (by linarith)
  have hKW := hK₀.trans hW
  have hKΩ : closedBall z (r / 2) ⊆ interior K :=
    (closedBall_subset_ball (by linarith : r / 2 < r)).trans ball_subset_interior_closedBall
  let Z (x : E) := (a x, fun i => v i x)
  let G (i : τ) := Ψ i ∘ Z
  have hVec : ContDiffOn ℝ 1 (fun x i => v i x) W := contDiffOn_pi.mpr hv
  have hZ : ContDiffOn ℝ 1 Z W := (ha.of_le (by norm_num)).prodMk hVec
  have hG (i : τ) : ContDiffOn ℝ 1 (G i) W := ((hΨ i).of_le (by norm_num)).comp hZ hMaps
  have hA₁ : ContDiffOn ℝ 1 A W := hA.of_le (by norm_num)
  have hGrad (i : τ) : ∃ C : ℝ≥0, HolderOnWith C α (∇ (v i)) K := by
    have hR : closedBall z (2 * (2 * r)) = closedBall z (4 * r) := by congr 1; ring
    obtain ⟨C, hC⟩ := holderGradient_ball_of_linearDivergence (z := z) (r := 2 * r)
      (by linarith) (hR.symm ▸ hW) hα hα₁ (hR.symm ▸ hEll) hA₁ (hG i) (hv i) (hTest i)
    exact ⟨C, hC.mono (closedBall_subset_ball (by linarith))⟩
  obtain ⟨kV, hkV⟩ := exists_holder_fderiv_finiteScalarFamily hKW v hv hGrad
  obtain ⟨kA, hkA⟩ := exists_holderOnWith_of_contDiffOn_compact hα₁.le hK W.isOpen hKW
    (hA.fderiv_of_isOpen W.isOpen (by norm_num) : ContDiffOn ℝ 1 (fderiv ℝ A) W)
  obtain ⟨ka, hka⟩ := exists_holderOnWith_of_contDiffOn_compact hα₁.le hK W.isOpen hKW
    (ha.fderiv_of_isOpen W.isOpen (by norm_num) : ContDiffOn ℝ 1 (fderiv ℝ a) W)
  let P : ((E →L[ℝ] X) × (E →L[ℝ] (τ → ℝ))) ≃ₗᵢ[ℝ] (E →L[ℝ] (X × (τ → ℝ))) :=
    ContinuousLinearMap.prodₗᵢ ℝ
  have hDZ : HolderOnWith (ka + kV) α (fderiv ℝ Z) K := by
    refine holderOnWith_congr_eqOn
      (P.isometry.comp_holderOnWith (holderOnWith_prodMk_of_sameExponent hka hkV))
      (fun x hx => ?_)
    exact (((ha.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) x (hKW hx)).differentiableWithinAt
      (by decide)).differentiableAt (W.isOpen.mem_nhds (hKW hx)) |>.fderiv_prodMk
      (((hVec x (hKW hx)).differentiableWithinAt (by decide)).differentiableAt
        (W.isOpen.mem_nhds (hKW hx)))
  intro i
  obtain ⟨kG, hkG⟩ := exists_holderOnWith_fderiv_comp_of_contDiffOn_compact hK W.isOpen hKW hS
    hZ (hΨ i) (fun x hx => hMaps (hKW hx)) hα hα₁.le hDZ
  obtain ⟨ku, hHu⟩ := hGrad i
  have hδVU : thickening (r / 8) (V : Set E) ⊆ U :=
    (thickening_ball z _ _).trans (ball_subset_ball (by linarith))
  have hΩW : Ω ≤ W := ball_subset_closedBall.trans (hKΩ.trans (interior_subset.trans hKW))
  have hTestΩ (φ : 𝓓(Ω, ℝ)) : ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (A x (∇ (v i) x) - G i x) = 0 := by
    let t : 𝓓(W, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩW⟩
    let H (x : E) := fderiv ℝ (φ : E → ℝ) x (A x (∇ (v i) x) - G i x)
    have hZero (x : E) (hx : x ∉ (Ω : Set E)) : H x = 0 := by
      unfold H
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (φ.tsupport_subset h)), zero_apply]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hZero).trans
      ((setIntegral_eq_integral_of_forall_compl_eq_zero (s := (W : Set E))
        (fun x hx => hZero x (fun h => hx (hΩW h)))).symm.trans (hTest i t))
  exact (contDiffOn_two_and_holder_gradientDerivative_of_linear_divergence
    hUΩ hVU rfl rfl (by linarith) (by linarith) (by linarith) hδVU
    hK hKW hKΩ hα hα₁ (hEll.mono_set hK₀) hA₁ (hG i) hkA hkG (hv i) hHu hTestΩ).1

#print axioms exists_holder_fderiv_finiteScalarFamily
#print axioms contDiffOn_two_family_of_linearDivergence_structuredSources
end PLaplaceGenus.Wolff
