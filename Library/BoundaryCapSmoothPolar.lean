import BoundaryCapRadialCoordinates
import SurfaceExtensionCoordinates
import TauCeti.Geometry.Manifold.Instances.Sphere

noncomputable section

set_option maxHeartbeats 2500000

open Set Function Metric Filter TauCeti Topology TauCeti.EuclideanHalfSpace
open scoped Manifold ContDiff

namespace PLaplaceGenus

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

local notation "I₁" => (𝓡 1)
local notation "IR" => 𝓘(ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "H₁" => EuclideanHalfSpace 1
local notation "N₁" => (𝓡∂ 1)
set_option quotPrecheck false in
local notation "P" => ((𝓡 1).prod (𝓡∂ 1))

theorem capDirection_pos_smul (r : ℝ) (hr : 0 < r) (u : Circle) :
    capDirection (r • (u : ℂ)) = u := by
  have hn : ‖r • (u : ℂ)‖ = r := by rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg hr.le]
  apply Subtype.ext
  rw [coe_capDirection (norm_pos_iff.mp (hn.symm ▸ hr)),hn,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

theorem norm_smul_capDirection {z : ℂ} (hz : z ≠ 0) :
    ‖z‖ • (capDirection z : ℂ) = z := by
  rw [coe_capDirection hz,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]

theorem contMDiffAt_capDirection {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt IC I₁ ∞ capDirection z := by
  let U : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ,isOpen_compl_singleton⟩
  let z' : U := ⟨z,hz⟩
  have H : ContMDiff IC I₁ ∞ (capDirection ∘ (Subtype.val : U → ℂ)) := by
    let normCircle (v : U) : Circle :=
      ⟨NormedSpace.normalize (v : ℂ), mem_sphere_zero_iff_norm.2
        (NormedSpace.norm_normalize_eq_one_iff.2 v.property)⟩
    have hNorm : ContMDiff IC I₁ ∞ normCircle :=
      contMDiff_normalize_sphere (E := ℂ) (n := 1) (m := ∞)
    have eq : capDirection ∘ (Subtype.val : U → ℂ) = normCircle := by
      funext v
      exact Subtype.ext (coe_capDirection v.property)
    rw [eq]
    exact hNorm
  let T (w : ℂ) : U := if h : w ≠ 0 then ⟨w,h⟩ else z'
  have hT : (Subtype.val ∘ T) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({0}ᶜ : Set ℂ) from hz)]
      with w hw
    simp [T,show w ≠ 0 from hw]
  have hsT : ContMDiffAt IC IC ∞ T z :=
    (TauCeti.ContMDiffAt.subtypeVal_comp_iff U T z).mp
      (contMDiffAt_id.congr_of_eventuallyEq hT)
  have hcomp : ContMDiffAt IC I₁ ∞ (capDirection ∘ Subtype.val) (T z) :=
    H (T z)
  exact (hcomp.comp z hsT).congr_of_eventuallyEq (hT.fun_comp capDirection).symm

/-- The smooth chart between the outer disk annulus and the positive
cylinder, in exact angle and distance from the attached unit circle. -/
def capPolar : PartialDiffeomorph IC P ℂ (Circle × H₁) ∞ where
  toFun z := (capDirection z,normalRay (‖z‖-1))
  invFun q := (1 + q.2.val 0 : ℝ) • (q.1 : ℂ)
  source := {z | 1 < ‖z‖}
  target := {q | 0 < q.2.val 0}
  map_source' := by
    intro z hz
    change 0 < (normalRay (‖z‖ - 1)).val 0
    rw [normalRay_coe_apply,max_eq_left (sub_nonneg.mpr hz.le)]
    exact sub_pos.mpr hz
  map_target' := by
    intro q hq
    change 0 < q.2.val 0 at hq
    change 1 < ‖(1 + q.2.val 0 : ℝ) • (q.1 : ℂ)‖
    rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg (by linarith)]
    linarith
  left_inv' := by
    intro z hz
    change 1 < ‖z‖ at hz
    change (1 + (normalRay (‖z‖ - 1)).val 0 : ℝ) • (capDirection z : ℂ) = z
    rw [normalRay_coe_apply,max_eq_left (sub_nonneg.mpr hz.le)]
    have heq : 1 + (‖z‖ - 1) = ‖z‖ := by ring
    rw [heq]
    exact norm_smul_capDirection (norm_pos_iff.mp (zero_lt_one.trans hz))
  right_inv' := by
    intro q hq
    change 0 < q.2.val 0 at hq
    have hr : 0 < (1 + q.2.val 0 : ℝ) := by linarith
    apply Prod.ext
    · exact capDirection_pos_smul _ hr q.1
    · change normalRay (‖(1 + q.2.val 0 : ℝ) • (q.1 : ℂ)‖ - 1) = q.2
      rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg hr.le,add_sub_cancel_left,
        normalRay_normalCoord]
  open_source := isOpen_lt continuous_const continuous_norm
  open_target := isOpen_lt continuous_const ((PiLp.proj 2 (fun _ : Fin 1 => ℝ) (𝕜 := ℝ) 0).continuous.comp
    (continuous_subtype_val.comp continuous_snd))
  contMDiffOn_toFun := by
    intro z hz
    change 1 < ‖z‖ at hz
    have hz0 := norm_pos_iff.mp (zero_lt_one.trans hz)
    refine ((contMDiffAt_capDirection hz0).prodMk
      ((SurfaceExtension.contMDiffAt_normalRay (sub_pos.mpr hz)).comp z
        ((contDiffAt_norm ℝ hz0).sub contDiffAt_const).contMDiffAt)).contMDiffWithinAt
  contMDiffOn_invFun := by
    have hq : ContMDiff N₁ IR ∞ (fun t : H₁ => t.val 0) :=
      ((PiLp.proj 2 (fun _ : Fin 1 => ℝ) (𝕜 := ℝ) 0).contDiff.contMDiff).comp
        (N₁).contMDiff
    exact ((contMDiff_const.add (hq.comp contMDiff_snd)).smul
      (contMDiff_coe_sphere.comp contMDiff_fst)).contMDiffOn

end PLaplaceGenus

#print axioms PLaplaceGenus.capPolar
