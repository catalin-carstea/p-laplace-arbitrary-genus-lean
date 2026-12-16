import WolffMovingReferenceTransition

noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane

/-- The open image of a fixed developing window under the literal
modulating homeomorphism. -/
def modulatedDevelopingWindow (F : E ≃ₜ E) (O : Opens E) : Opens E :=
  ⟨F '' (O : Set E), F.isOpenMap _ O.isOpen⟩

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The protected fixed chart data give both scaled changes between any
smaller fixed reference window and its moving developing window. The
readout identities use the actual moving sheet inverse. -/
theorem actualReferenceMovingTransition_of_bounds
    {M ι : Type*} [TopologicalSpace M]
    {c : ι → RelativelyCompactSurfaceChart M} {e : ι → OpenPartialHomeomorph M E}
    {D G : Set M} (Q : ReferenceDevelopingWindows c e D G) (i : ι)
    (F : E ≃ₜ E) (sheet : OpenPartialHomeomorph M E)
    (hRead : (sheet.symm : E → M) = (e i).symm ∘ F.symm)
    (g r : E → E) (hg : ContDiff ℝ ∞ g) (hr : ContDiff ℝ ∞ r)
    (hgRead : EqOn g (Q.transition i) (Q.K₁ i))
    (hrRead : EqOn r (Q.transition i).symm (Q.L₁ i))
    (U : Opens E) (hU : (U : Set E) ⊆ Q.V i)
    {h L A B m d Dmax : ℝ} (hh : 0 < h) (h₁ : h ≤ 1)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hm : 0 ≤ m) (hD : 0 ≤ Dmax)
    (hgJet : ∀ q ∈ Q.K₁ i, m ≤ |(fderiv ℝ g q).det| ∧
      ‖iteratedFDeriv ℝ 1 g q‖ ≤ L ∧ ‖iteratedFDeriv ℝ 2 g q‖ ≤ L)
    (hrJet : ∀ q ∈ Q.L₁ i, m ≤ |(fderiv ℝ r q).det| ∧
      ‖iteratedFDeriv ℝ 1 r q‖ ≤ L ∧ ‖iteratedFDeriv ℝ 2 r q‖ ≤ L)
    (hF : ContDiff ℝ ∞ (F : E → E))
    (hInv : ContDiff ℝ ∞ (F.symm : E → E))
    (hFjet : ∀ q ∈ Q.Vdev i, d ≤ |(fderiv ℝ (F : E → E) q).det| ∧
      ‖iteratedFDeriv ℝ 1 (F : E → E) q‖ ≤ B ∧
      h * ‖iteratedFDeriv ℝ 2 (F : E → E) q‖ ≤ B)
    (hIjet : ∀ q ∈ modulatedDevelopingWindow F (Q.Vdev i),
      Dmax⁻¹ ≤ |(fderiv ℝ (F.symm : E → E) q).det| ∧
      ‖iteratedFDeriv ℝ 1 (F.symm : E → E) q‖ ≤ A ∧
      h * ‖iteratedFDeriv ℝ 2 (F.symm : E → E) q‖ ≤ A) :
    let V := F '' (Q.transition i '' (U : Set E))
    ScaledH2CoordinateChange h (B * L) (d * m) (B * L + B * L^2) U V (F ∘ g) ∧
      ScaledH2CoordinateChange h (L * A) (m * Dmax⁻¹) (L * A + L * A^2) V U (r ∘ F.symm) ∧
      EqOn (c i).coordinates.symm (sheet.symm ∘ (F ∘ g)) U ∧
      EqOn sheet.symm ((c i).coordinates.symm ∘ (r ∘ F.symm)) V := by
  let T := Q.transition i
  have hUK : (U : Set E) ⊆ Q.K₁ i := hU.trans (Q.buffers i).2.2.2.2.1
  have hUV : T '' (U : Set E) ⊆ Q.Vdev i := by
    rw [Q.Vdev_eq]
    exact image_mono hU
  have hUL : T '' (U : Set E) ⊆ Q.L₁ i :=
    hUV.trans (Q.developing_buffers i).2.2.2.2.1
  have hBase : EqOn ((e i).symm ∘ T) (c i).coordinates.symm U := by
    intro q hq
    rw [Function.comp_apply, Q.forward i, Function.comp_apply]
    exact (e i).left_inv (Q.reference_inverse_maps i (hUK hq))
  have hData := movingReferenceTransition_of_bounds T F g r
    (c i).coordinates.symm (e i).symm hg hr hF hInv
    (hUK.trans (Q.transition_source i)) (hgRead.mono hUK) (hrRead.mono hUL) hBase
    hh h₁ hL hB hm hD
    (fun q hq => hgJet q (hUK hq)) (fun q hq => hrJet q (hUL hq))
    (fun q hq => hFjet q (hUV hq)) (fun q hq => hIjet q (image_mono hUV hq))
  rw [hRead]
  exact hData

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.actualReferenceMovingTransition_of_bounds
