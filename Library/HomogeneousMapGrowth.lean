import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Prod


open Set Function Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace PLaplaceGenus

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Scaling only the second variable as a continuous linear map. -/
def linearFiberDilation (r : ℝ) : (X × E) →L[ℝ] (X × E) :=
  (ContinuousLinearMap.fst ℝ X E).prod (r • ContinuousLinearMap.snd ℝ X E)

@[simp] theorem linearFiberDilation_apply (r : ℝ) (v : X × E) :
    linearFiberDilation r v = (v.1, r • v.2) := rfl

theorem norm_linearFiberDilation_le (r : ℝ) :
    ‖linearFiberDilation (X := X) (E := E) r‖ ≤ max 1 |r| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left _ _)) fun v => ?_
  rw [linearFiberDilation_apply, Prod.norm_def, max_le_iff, norm_smul, Real.norm_eq_abs]
  constructor
  · exact (norm_fst_le v).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  · exact mul_le_mul (le_max_right _ _) (norm_snd_le v) (norm_nonneg _)
      (le_trans zero_le_one (le_max_left _ _))

theorem fderiv_eq_scale_fderiv_comp_linearFiberDilation
    {f : X × E → F} {d : ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ (u : X × E), u.2 ≠ 0 → DifferentiableAt ℝ f u)
    (hscale : ∀ x z (t : ℝ), 0 < t → f (x, t • z) = t^d • f (x, z))
    (x : X) {z : E} (hz : z ≠ 0) :
    fderiv ℝ f (x, r • z) =
      r ^ d • (fderiv ℝ f (x, z)).comp (linearFiberDilation r⁻¹) := by
  let A := linearFiberDilation (X := X) (E := E) r
  have hrd : (r • z : E) ≠ 0 := smul_ne_zero hr.ne' hz
  have hLd : HasFDerivAt (f ∘ A)
      ((fderiv ℝ f (x, r • z)).comp A) (x, z) :=
    (hf (x, r • z) hrd).hasFDerivAt.comp (x, z) A.hasFDerivAt
  have hRd : HasFDerivAt (fun u => r ^ d • f u)
      (r ^ d • fderiv ℝ f (x, z)) (x, z) :=
    (hf (x, z) hz).hasFDerivAt.const_smul _
  have heq : (f ∘ A) = fun u => r ^ d • f u := by
    funext u
    exact hscale u.1 u.2 r hr
  rw [heq] at hLd
  have h := hLd.unique hRd
  apply ContinuousLinearMap.ext
  intro v
  have hrw := congrArg (fun D : (X × E) →L[ℝ] F => D (linearFiberDilation r⁻¹ v)) h
  simpa only [ContinuousLinearMap.comp_apply, smul_apply, linearFiberDilation_apply, A,
    smul_smul, mul_inv_cancel₀ hr.ne', one_smul, Prod.mk.eta] using hrw

set_option maxHeartbeats 5500000 in
/-- Homogeneous growth estimates controlled by the compact family of
unit directions. The derivative bound retains separate powers for
variations of the parameter and of the fiber. -/
theorem exists_growth_constants_of_fiber_homogeneous
    [FiniteDimensional ℝ E] [Nontrivial E]
    {f : X × E → F} {d : ℝ} (_hd : 1 ≤ d)
    (hzero : ∀ x, f (x, (0 : E)) = 0)
    (hf : ContDiffOn ℝ 1 f {u : X × E | u.2 ≠ 0})
    (hscale : ∀ x z (r : ℝ), 0 < r → f (x, r • z) = r^d • f (x, z))
    {K : Set X} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ z : E,
      ‖f (x,z)‖ ≤ C * ‖z‖ ^ d ∧
      (z ≠ 0 → ∀ v : X × E,
        ‖fderiv ℝ f (x,z) v‖ ≤
          C * (‖z‖ ^ d * ‖v.1‖ + ‖z‖ ^ (d - 1) * ‖v.2‖)) := by
  let W : Set (X × E) := {u | u.2 ≠ 0}
  have hWo : IsOpen W := isOpen_ne_fun continuous_snd continuous_const
  let K' := K ×ˢ sphere (0 : E) 1
  have hK' : IsCompact K' := hK.prod (isCompact_sphere _ _)
  have hsub : K' ⊆ W := fun q hq =>
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.1 hq.2]; exact one_ne_zero)
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  obtain ⟨A, hA⟩ := hK'.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hWo le_rfl).mono hsub)
  let C := max 0 (max M A)
  have hC : 0 ≤ C := le_max_left _ _
  have hMA : M ≤ C ∧ A ≤ C := ⟨(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨C, hC, fun x hx z => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · rw [hzero, norm_zero]
    exact ⟨mul_nonneg hC (Real.rpow_nonneg (norm_nonneg (0 : E)) _), fun h => False.elim (h rfl)⟩
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  let t := r⁻¹ • z
  have ht : t ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖r⁻¹ • z‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), show ‖z‖ = r from rfl, inv_mul_cancel₀ hr.ne']
  have ht₀ : t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.1 ht]; exact one_ne_zero)
  have hz' : r • t = z := by dsimp only [t]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hxt : (x,t) ∈ K' := ⟨hx, ht⟩
  have hvalue : ‖f (x,z)‖ ≤ C * r^d := by
    rw [← hz', hscale x t r hr, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM _ hxt).trans hMA.1) (Real.rpow_nonneg hr.le _)
  refine ⟨hvalue, fun _ v => ?_⟩
  have hdif (u : X × E) (hu : u.2 ≠ 0) : DifferentiableAt ℝ f u :=
    (hf.differentiableOn one_ne_zero u hu).differentiableAt (hWo.mem_nhds hu)
  have hDL := fderiv_eq_scale_fderiv_comp_linearFiberDilation hr hdif hscale x ht₀
  rw [hz'] at hDL
  rw [hDL, smul_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),
    ContinuousLinearMap.comp_apply]
  calc
    _ ≤ r^d * (‖fderiv ℝ f (x,t)‖ * ‖linearFiberDilation r⁻¹ v‖) :=
      mul_le_mul_of_nonneg_left ((fderiv ℝ f (x,t)).le_opNorm _) (Real.rpow_nonneg hr.le _)
    _ ≤ r^d * (C * (‖v.1‖ + r⁻¹ * ‖v.2‖)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul ((hA _ hxt).trans hMA.2) ?_ (norm_nonneg _) hC)
        (Real.rpow_nonneg hr.le _)
      rw [linearFiberDilation_apply, Prod.norm_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (norm_nonneg _))
    _ = _ := by
      have hrpow : r ^ d * r⁻¹ = r ^ (d - 1) := by rw [Real.rpow_sub hr, Real.rpow_one, div_eq_mul_inv]
      linear_combination C * ‖v.2‖ * hrpow

end PLaplaceGenus

#print axioms PLaplaceGenus.fderiv_eq_scale_fderiv_comp_linearFiberDilation
#print axioms PLaplaceGenus.exists_growth_constants_of_fiber_homogeneous
