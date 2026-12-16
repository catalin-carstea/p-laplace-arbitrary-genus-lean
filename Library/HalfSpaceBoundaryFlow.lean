import HalfSpaceInwardFlowSmooth
import HalfSpaceBoundaryInverse

noncomputable section

open Set Metric
open scoped ContDiff

namespace PLaplaceGenus

open TauCeti.HalfSpaceExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump (ℝ × E)]

/-- The inward half-space flow gives a local collar from the boundary
initial data. The ambient partial homeomorphism restricts to the half-space
and has forward and inverse smooth up to the boundary on that side. -/
theorem exists_halfSpaceBoundaryFlow (v : ℝ × E → ℝ × E) {U : Set (ℝ × E)}
    (hU : IsOpen U) {p : E} (hp : (0, p) ∈ U)
    (hv : ContDiffOn ℝ ∞ v (upperHalfSpace E ∩ U)) (hin : 0 < (v (0, p)).1) :
    ∃ (Φ : (ℝ × E) → ℝ → ℝ × E) (δ : ℝ)
      (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)),
      (∀ z, Φ z 0 = z) ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ (fun q : (ℝ × E) × ℝ ↦ Φ q.1 q.2)
        ((upperHalfSpace E ∩ ball (0, p) δ) ×ˢ Ico 0 δ) ∧
      (∀ z ∈ ball (0, p) δ, 0 ≤ z.1 →
        ∀ t ∈ Ico 0 δ, Φ z t ∈ upperHalfSpace E ∩ U ∧ HasDerivAt (Φ z) (v (Φ z t)) t) ∧
      (e : (ℝ × E) → ℝ × E) = (fun q ↦ Φ (0, q.2) q.1) ∧ (0, p) ∈ e.source ∧
      (∀ x ∈ e.source, x ∈ upperHalfSpace E ↔ e x ∈ upperHalfSpace E) ∧
      ContDiffOn ℝ ∞ e (upperHalfSpace E ∩ e.source) ∧
      ContDiffOn ℝ ∞ e.symm (upperHalfSpace E ∩ e.target) := by
  obtain ⟨Φ, hΦA, hzero, δ, hδ, hsm, hprop⟩ :=
    exists_halfSpaceInwardLocalFlow_smooth_withAmbientC1 v hU hp hv hin
  let F : ℝ × E → ℝ × E := fun q ↦ Φ (0, q.2) q.1
  let G : ℝ × E → (ℝ × E) × ℝ := fun q ↦ ((0, q.2), q.1)
  have hG {k : ℕ∞ω} : ContDiff ℝ k G :=
    (contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst
  have hFA : ContDiffAt ℝ 1 F (0, p) := hΦA.comp (0, p) hG.contDiffAt
  let W : Set (ℝ × E) := Iio δ ×ˢ ball p δ
  have hW : IsOpen W := isOpen_Iio.prod isOpen_ball
  have hpW : (0, p) ∈ W := ⟨hδ, mem_ball_self hδ⟩
  have hFsm : ContDiffOn ℝ ∞ F (upperHalfSpace E ∩ W) := by
    refine hsm.comp hG.contDiffOn ?_
    intro q hq
    have hball : (0, q.2) ∈ ball ((0 : ℝ), p) δ := by
      simpa only [mem_ball, Prod.dist_eq, max_lt_iff, dist_self, hδ, true_and] using hq.2.2
    exact ⟨⟨mem_upperHalfSpace.mpr le_rfl, hball⟩, ⟨mem_upperHalfSpace.mp hq.1, hq.2.1⟩⟩
  have ht : HasDerivAt (fun t ↦ F (t, p)) (v (0, p)) 0 := by
    simpa only [F, hzero] using (hprop (0, p) (mem_ball_self hδ) le_rfl 0 ⟨le_rfl, hδ⟩).2
  obtain ⟨e, he, he0, heW, hside, hinv⟩ :=
    exists_halfSpaceBoundaryInverse hW hpW hFA hFsm (fun x ↦ hzero (0, x)) ht hin
  refine ⟨Φ, δ, e, hzero, hδ, hsm, hprop, he, he0, hside, ?_, hinv⟩
  rw [he]
  exact hFsm.mono (inter_subset_inter_right _ heW)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpaceBoundaryFlow
