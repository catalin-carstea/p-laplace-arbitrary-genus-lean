import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient

noncomputable section

open Filter Set Function TopologicalSpace TauCeti
open scoped ContDiff Gradient BigOperators Topology

namespace PLaplaceGenus.Wolff

/-- Extend a smooth coordinate function near a compact patch by
multiplying it by a fixed smooth cutoff. -/
theorem exists_contDiff_compactSupport_eq_near_compact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {g : E → F} (hg : ContDiffOn ℝ ∞ g U) :
    ∃ G : E → F, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ tsupport G ⊆ U ∧
      ∀ x ∈ K, G =ᶠ[𝓝 x] g := by
  obtain ⟨χ, hχ, _, hχone, hχc, hχU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  let G := fun x => χ x • g x
  have hG : ContDiff ℝ ∞ G := by
    apply contDiff_iff_contDiffAt.2
    intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hg.contDiffAt (hU.mem_nhds hx))
    · have hχx : x ∉ tsupport χ := fun h => hx (hχU h)
      have hNear : ∀ᶠ y in 𝓝 x, y ∈ (tsupport χ)ᶜ :=
        (isClosed_tsupport χ).isOpen_compl.mem_nhds hχx
      have he : G =ᶠ[𝓝 x] fun _ => (0 : F) := hNear.mono fun y hy => by
        change χ y • g y = 0
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hSupp : tsupport G ⊆ tsupport χ := closure_mono (fun x hx => by
    apply mem_support.mpr
    intro hzero
    exact hx (by simp only [G, hzero, zero_smul]))
  refine ⟨G, hG, hχc.smul_right, hSupp.trans hχU, ?_⟩
  intro x hx
  refine (hχone x hx).mono fun y hy => ?_
  change χ y • g y = g y
  rw [hy, one_smul]

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- A smooth compactly supported scalar cutoff has fixed bounds for
its value, gradient and the gradients of its directional derivatives. -/
theorem exists_H2_smooth_cutoff_bounds {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hK : HasCompactSupport a) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, |a x| ≤ M) ∧ (∀ x, ‖∇ a x‖ ≤ M) ∧
      ∀ i x, ‖∇ (fun y => fderiv ℝ a y (e i)) x‖ ≤ M := by
  classical
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuous ha.continuous
  obtain ⟨B, hB⟩ := (hK.fderiv ℝ).exists_bound_of_continuous (ha.continuous_fderiv (by simp))
  let d (i : Fin 2) (x : E) := fderiv ℝ a x (e i)
  have hd (i : Fin 2) : ContDiff ℝ ∞ (d i) :=
    (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  choose C hC using fun i =>
    ((hK.fderiv_apply ℝ (e i)).fderiv ℝ).exists_bound_of_continuous
      ((hd i).continuous_fderiv (by simp))
  let D : ℝ := ∑ i, |C i|
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => abs_nonneg _
  let M := max (max |A| |B|) D
  have hM : 0 ≤ M := hD.trans (le_max_right _ _)
  have hAM : A ≤ M := (le_abs_self A).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hBM : B ≤ M := (le_abs_self B).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hCM (i : Fin 2) : C i ≤ M := (le_abs_self (C i)).trans
    ((Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (le_max_right _ _))
  refine ⟨M, hM, fun x => ?_, fun x => ?_, fun i x => ?_⟩
  · exact (Real.norm_eq_abs (a x) ▸ hA x).trans hAM
  · rw [norm_gradient_eq_norm_fderiv]
    exact (hB x).trans hBM
  · rw [norm_gradient_eq_norm_fderiv]
    exact (hC i x).trans (hCM i)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_contDiff_compactSupport_eq_near_compact
#print axioms PLaplaceGenus.Wolff.exists_H2_smooth_cutoff_bounds
