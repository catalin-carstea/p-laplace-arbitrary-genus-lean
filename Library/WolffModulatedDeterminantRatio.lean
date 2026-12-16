import WolffGlobalModulatedDeveloping
import Proof.WolffParametricAdaptedJacobian
import Mathlib.Topology.Instances.Matrix

noncomputable section
set_option maxHeartbeats 1600000

open Set Filter Function
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual wavelength-dependent Euclidean remapping of a developing
sheet has a positive Jacobian, bounded above and below on a fixed window. -/
theorem exists_uniform_parametricAdaptation_det {p : ℝ} (hp : 1 < p)
    (B Θ : ℝ × E → ℝ) (hB : ContDiff ℝ (⊤ : ℕ∞) B)
    (hΘ : ContDiff ℝ (⊤ : ℕ∞) Θ) {K : Set E} (hK : IsCompact K) :
    ∃ ε d D : ℝ, 0 < ε ∧ 0 < d ∧ 0 < D ∧
      ∀ h ∈ Ioc (0 : ℝ) ε, ∀ q ∈ K,
        DifferentiableAt ℝ (euclideanModulatedAdaptation hp h (B.curry h) (Θ.curry h)) q ∧
        d ≤ (fderiv ℝ (euclideanModulatedAdaptation hp h (B.curry h) (Θ.curry h)) q).det ∧
        (fderiv ℝ (euclideanModulatedAdaptation hp h (B.curry h) (Θ.curry h)) q).det ≤ D := by
  obtain ⟨ε,d,hε,hε₁,hd,hgap⟩ := exists_det_gap_parametricAdaptedJacobian hp B Θ hB hΘ hK
  let J : ℝ × (E × ℝ) → Mat₂ := parametricAdaptedJacobian hp B Θ
  let G : ℝ × (E × ℝ) → ℝ := fun z => (J z).det
  have hJ : Continuous J := continuous_pi fun i => continuous_pi fun j =>
    (contDiff_parametricAdaptedJacobian hp B Θ hB hΘ i j).continuous
  have hG : Continuous G := hJ.matrix_det
  have hper (h : ℝ) (q : E) : Periodic (fun s => G (h,q,s)) (period p) :=
    fun s => congrArg Matrix.det (periodic_parametricAdaptedJacobian hp B Θ h q s)
  let Q : Set (ℝ × (E × ℝ)) := Icc (0 : ℝ) 1 ×ˢ (K ×ˢ Icc 0 (period p))
  have hQ : IsCompact Q := isCompact_Icc.prod (hK.prod isCompact_Icc)
  obtain ⟨D,hBound⟩ := hQ.exists_bound_of_continuousOn hG.continuousOn
  refine ⟨ε,d,max 1 D,hε,hd,zero_lt_one.trans_le (le_max_left ..),fun h hh q hq => ?_⟩
  have hDer := hasFDerivAt_parametricAdaptedJacobian hp hh.1.ne' B Θ hB hΘ q
  refine ⟨hDer.differentiableAt,?_⟩
  have he : (fderiv ℝ (euclideanModulatedAdaptation hp h (B.curry h) (Θ.curry h)) q).det =
      G (h,q,q 1 / h) := by
    rw [hDer.fderiv]
    let A := J (h,q,q 1 / h)
    let L := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A
    change L.det = A.det
    have hJread : euclideanJacobian L = A := euclideanJacobian_matrixOperator A
    have hDread : (euclideanJacobian L).det = L.det := by
      rw [euclideanJacobian, LinearMap.det_toMatrix]
    rw [← hDread,hJread]
  rw [he]
  refine ⟨hgap h hh q hq _,?_⟩
  obtain ⟨s,hs,hSame⟩ := (hper h q).exists_mem_Ico₀ (period_pos hp) (q 1 / h)
  change G (h,q,q 1 / h) = G (h,q,s) at hSame
  rw [hSame]
  have hu := hBound (h,q,s) ⟨⟨hh.1.le,hh.2.trans hε₁⟩,hq,Ico_subset_Icc_self hs⟩
  rw [Real.norm_eq_abs] at hu
  exact (le_abs_self _).trans (hu.trans (le_max_right ..))

/-- Exact chart-coordinate determinant multiplication for the literal global
phase when the two slow Euclidean representatives agree near the chart point. -/
theorem globalModulatedDeveloping_chart_det_eq
    {M : Type*} {p h : ℝ} (hp : 1 < p) (hh : h ≠ 0)
    (κ : M → E) (b θ : M → ℝ) (c : E → M) (q : E)
    (B Θ : ℝ × E → ℝ) (hB : ContDiff ℝ (⊤ : ℕ∞) B)
    (hΘ : ContDiff ℝ (⊤ : ℕ∞) Θ) (hκ : DifferentiableAt ℝ (κ ∘ c) q)
    (hb : b ∘ c =ᶠ[𝓝 q] (B.curry h) ∘ κ ∘ c)
    (hθ : θ ∘ c =ᶠ[𝓝 q] (Θ.curry h) ∘ κ ∘ c) :
    let F := euclideanModulatedAdaptation hp h (B.curry h) (Θ.curry h)
    (globalModulatedDeveloping hp h κ b θ ∘ c) =ᶠ[𝓝 q] F ∘ κ ∘ c ∧
      (fderiv ℝ (globalModulatedDeveloping hp h κ b θ ∘ c) q).det =
        (fderiv ℝ F (κ (c q))).det * (fderiv ℝ (κ ∘ c) q).det := by
  dsimp only
  let F := euclideanModulatedAdaptation hp h (B.curry h) (Θ.curry h)
  have he : (globalModulatedDeveloping hp h κ b θ ∘ c) =ᶠ[𝓝 q] F ∘ (κ ∘ c) := by
    filter_upwards [hb,hθ] with y hy hz
    change b (c y) = B (h,κ (c y)) at hy
    change θ (c y) = Θ (h,κ (c y)) at hz
    simp only [Function.comp_apply, globalModulatedDeveloping,F,
      euclideanModulatedAdaptation,Function.curry,hy,hz]
  refine ⟨he,?_⟩
  have hF := (hasFDerivAt_parametricAdaptedJacobian hp hh B Θ hB hΘ (κ (c q))).differentiableAt
  rw [he.fderiv_eq, fderiv_comp q hF hκ, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  rfl

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_parametricAdaptation_det
#print axioms PLaplaceGenus.Wolff.globalModulatedDeveloping_chart_det_eq
