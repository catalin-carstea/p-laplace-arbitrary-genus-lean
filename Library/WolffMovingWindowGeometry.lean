import WolffAffineBallWkp

noncomputable section

open Function Metric Set Topology TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι : Type*} [TopologicalSpace M]

/-- Remapping a window changes its chart labels while preserving its
physical image under the exact inverse sheet. -/
theorem movingWindow_inverse_image
    (e g : OpenPartialHomeomorph M E) (F : E ≃ₜ E)
    (hInverse : (g.symm : E → M) = e.symm ∘ F.symm) (U : Set E) :
    g.symm '' (F '' U) = e.symm '' U := by
  rw [hInverse,image_image]
  exact (show EqOn ((e.symm ∘ F.symm) ∘ F) e.symm U from fun q _ =>
    congrArg e.symm (F.symm_apply_apply q)).image_eq

/-- The literal moving windows on the larger inverse region retain the
whole physical cover required by the intrinsic adjoint estimate. -/
theorem exists_movingWindow_cover_read
    (e g : ι → OpenPartialHomeomorph M E) (F : ι → E ≃ₜ E)
    (hInverse : ∀ i, ((g i).symm : E → M) = (e i).symm ∘ (F i).symm)
    {D : Set M} {U : ι → Set E}
    (hCover : D = ⋃ i, (e i).symm '' U i) :
    ∀ x ∈ D, ∃ i q, q ∈ F i '' U i ∧ (g i).symm q = x := by
  intro x hx
  rw [hCover,mem_iUnion] at hx
  obtain ⟨i,hi⟩ := hx
  rw [← movingWindow_inverse_image (e i) (g i) (F i) (hInverse i)] at hi
  obtain ⟨q,hq,hx⟩ := hi
  exact ⟨i,q,hq,hx⟩

/-- A wavelength ball in rescaled coordinates stays in the prescribed
moving window whenever its physical radius fits the compact buffer. -/
theorem mapsTo_affineDilation_ball_of_margin
    {h R δ : ℝ} (hh : 0 < h) (hR : h*R ≤ δ)
    {q : E} {U : Set E} (hMargin : closedBall q δ ⊆ U) :
    MapsTo (affineDilation q h) (ball 0 R) U := by
  apply mapsTo_iff_image_subset.mpr
  rw [affineDilation_image_ball_zero q h hh]
  exact (ball_subset_closedBall.trans (closedBall_subset_closedBall hR)).trans hMargin

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.movingWindow_inverse_image
#print axioms PLaplaceGenus.Wolff.exists_movingWindow_cover_read
#print axioms PLaplaceGenus.Wolff.mapsTo_affineDilation_ball_of_margin
