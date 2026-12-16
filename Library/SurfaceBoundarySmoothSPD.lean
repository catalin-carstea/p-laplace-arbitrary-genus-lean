import HalfSpaceLocalSmoothExtension
import HalfBallTrace
import UniformMetricPositivity

noncomputable section

open Set Filter Function Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

namespace PLaplaceGenus

open TauCeti.HalfSpaceExtension

/-- A smooth positive definite matrix read on the closed half-plane
extends smoothly across a flat face and remains positive definite nearby. -/
theorem exists_smooth_spd_halfPlane_germ
    (A : ChartPlane → Mat₂) {U : Set ChartPlane} (hU : IsOpen U)
    {q₀ : ChartPlane} (hq : q₀ ∈ U) (hq₀ : q₀ 0 = 0)
    (hA : ContDiffOn ℝ ∞ A ({q : ChartPlane | 0 ≤ q 0} ∩ U))
    (hpos : ∀ q ∈ {q : ChartPlane | 0 ≤ q 0} ∩ U, (A q).PosDef) :
    ∃ G : ChartPlane → Mat₂, ContDiff ℝ ∞ G ∧
      ∀ᶠ q in 𝓝 q₀, (G q).PosDef ∧ (0 ≤ q 0 → G q = A q) := by
  let L : ChartPlane ≃L[ℝ] ℝ × ℝ :=
    chartToNormalPlane.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ)
  have hL0 (q : ChartPlane) : (L q).1 = q 0 := rfl
  have hLsymm0 (q : ℝ × ℝ) : L.symm q 0 = q.1 := by rw [← hL0, L.apply_symm_apply]
  let V := L.symm ⁻¹' U
  have hV : IsOpen V := hU.preimage L.symm.continuous
  have hp : ((0 : ℝ), (L q₀).2) = L q₀ := Prod.ext (hq₀.symm.trans (hL0 q₀).symm) rfl
  have hqV : ((0 : ℝ), (L q₀).2) ∈ V := by
    rw [hp]
    change L.symm (L q₀) ∈ U
    rwa [L.symm_apply_apply]
  have hRead : ContDiffOn ℝ ∞ (A ∘ L.symm) (upperHalfSpace ℝ ∩ V) :=
    hA.comp L.symm.contDiff.contDiffOn (fun z hz => by
      refine ⟨?_, hz.2⟩
      change 0 ≤ L.symm z 0
      rw [hLsymm0]
      exact mem_upperHalfSpace.mp hz.1)
  obtain ⟨B, hB, hEq⟩ :=
    SurfaceExtension.exists_local_smoothExtension_halfSpace (A ∘ L.symm) hV _ hqV hRead
  let C := B ∘ L
  have hC := hB.comp L.contDiff
  rw [hp] at hEq
  have hEq' : ∀ᶠ q in 𝓝 q₀, 0 ≤ q 0 → C q = A q := by
    filter_upwards [L.continuous.continuousAt.eventually hEq] with q hq' hqpos
    simpa only [C, Function.comp_apply, L.symm_apply_apply] using hq' (hL0 q ▸ hqpos)
  let G (q : ChartPlane) : Mat₂ := (1 / 2 : ℝ) • (C q + (C q)ᵀ)
  have hGt : ∀ q, (G q).IsHermitian := by
    intro q
    ext i j
    simp [G, add_comm]
  have hG : ContDiff ℝ ∞ G := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    have hCij (i j : Fin 2) := contDiff_pi.mp (contDiff_pi.mp hC i) j
    exact contDiff_const.mul ((hCij i j).add (hCij j i))
  have hGeq : ∀ᶠ q in 𝓝 q₀, 0 ≤ q 0 → G q = A q := by
    filter_upwards [hEq', hU.mem_nhds hq] with q heq hqU hqpos
    have hsym : (A q)ᵀ = A q := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (show (A q)ᴴ = A q from (hpos q ⟨hqpos, hqU⟩).isHermitian)
    change (1 / 2 : ℝ) • (C q + (C q)ᵀ) = A q
    rw [heq hqpos, hsym, ← two_smul ℝ, smul_smul]
    norm_num
  have hGq : G q₀ = A q₀ := hGeq.self_of_nhds (by simp [hq₀])
  have hGpos := eventually_posDef_compactMetricFamily (fun q (_ : Unit) => G q) q₀
    (hG.continuous.comp continuous_fst) (Eventually.of_forall (fun q _ => hGt q))
    (fun _ => hGq ▸ hpos q₀ ⟨by simp [hq₀], hq⟩)
  exact ⟨G, hG, hGpos.mp (hGeq.mono fun _ hEqG hP => ⟨hP (), hEqG⟩)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_smooth_spd_halfPlane_germ
