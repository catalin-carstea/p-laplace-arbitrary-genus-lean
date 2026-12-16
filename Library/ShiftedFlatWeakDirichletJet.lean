import PlanarFlatWeakH4
import ShiftedFlatHalfBallSobolevDirichletJet

noncomputable section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Filter Set Metric TopologicalSpace MeasureTheory Matrix TauCeti TauCeti.PDE
open scoped NNReal ENNReal ContDiff Distributions InnerProductSpace Gradient

namespace PLaplaceGenus

open DirichletHolder

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- From the local H² weak equation and the zero-trace global witness on a flat
half-ball, obtain the actual C²,α Dirichlet jet on the concentric quarter-ball. -/
theorem exists_shiftedFlatHalfBall_dirichletJet_of_weak_H2
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    (j k : Fin 2) (hjk : j ≠ k) (c : E) (hc : c k = 0) {r : ℝ} (hr : 0 < r)
    {U : Set E} (hU : IsOpen U) (hBU : closedBall c r ⊆ U)
    {A a : E → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam lam₀ Lam₀ : ℝ} {K K₀ : ℝ≥0}
    (hEll : UniformlyEllipticOn (shiftedFlatHalfBallOpen k c r) a lam Lam)
    (hLip : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) (shiftedFlatHalfBallOpen k c r))
    (hEll₀ : UniformlyEllipticOn (coordinateHalfSpace k : Set E) A lam₀ Lam₀)
    (hLip₀ : LipschitzOnWith K₀ (fun x => matrixBilinearForm (A x)) (coordinateHalfSpace k : Set E))
    (ha : ∀ i l, ContDiffOn ℝ 3 (fun x => a x i l) U) (hAk : ∀ x ∈ U, a x k k ≠ 0)
    {f : Lp ℝ 2 ((volume : Measure E).restrict (coordinateHalfSpace k : Set E))}
    {w : W1p0 volume (coordinateHalfSpace k) 2} (hw : IsWeakSolutionDirichlet A 0 0 f w) :
    let Ω : Opens E := ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩
    ∀ {u : W1p volume Ω 2},
    ((W1p.value w.val : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] (W1p.value u : E → ℝ)) →
    ∀ (W F : Wkp volume Ω 2 2), Wkp.value 2 W = W1p.value u →
    (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x, (φ : E → ℝ) x • Wkp.value 2 F x) →
    ∃ J : dirichletGraph (F := ℝ) α (shiftedFlatHalfBallCore k c (r / 4)) (shiftedFlatHalfBallOpen k c (r / 4))
        {x | (x : E) ∈ ball c (r / 4) ∧ (x : E) k = 0},
      domainRead (shiftedFlatHalfBallCore k c (r / 4)) (⇑J.val.1)
        =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c (r / 4))] (W1p.value u : E → ℝ) := by
  intro Ω u huv W F hW hu
  let H := coordinateHalfSpace k
  let V₀ : Opens E := ⟨ball c r, isOpen_ball⟩
  let V₁ : Opens E := ⟨ball c (r / 2), isOpen_ball⟩
  let V₂ : Opens E := ⟨ball c (r / 4), isOpen_ball⟩
  have hΩH : Ω ≤ H := fun _ hx => hx.2
  have hgeo : (Ω : Set E) ∩ V₀ = (H : Set E) ∩ V₀ := by
    change (ball c r ∩ {x | 0 < x k}) ∩ ball c r = {x | 0 < x k} ∩ ball c r
    ext x
    exact ⟨fun hx => ⟨hx.1.2, hx.2⟩, fun hx => ⟨⟨hx.2, hx.1⟩, hx.2⟩⟩
  have hΩcl : closure (Ω : Set E) ⊆ closedBall c r :=
    (closure_mono (show (Ω : Set E) ⊆ ball c r from inter_subset_left)).trans
      closure_ball_subset_closedBall
  have hΩ : IsCompact (closure (Ω : Set E)) :=
    (isCompact_closedBall c r).of_isClosed_subset isClosed_closure hΩcl
  have h₁ : closure (V₁ : Set E) ⊆ V₀ :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have h₂ : closure (V₂ : Set E) ⊆ V₁ :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hC₁ : IsCompact (closure (V₁ : Set E)) :=
    (isCompact_closedBall c (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hC₂ : IsCompact (closure (V₂ : Set E)) :=
    (isCompact_closedBall c (r / 4)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hDom : ((Ω : Set E) ∩ V₀) ⊆ shiftedFlatHalfBallOpen k c r := inter_subset_left
  obtain ⟨Z, hZ⟩ := planar_flat_weak_H4_of_H2 hΩH hgeo hΩ h₁ h₂ hC₁ hC₂
    hU (hΩcl.trans hBU) j k hjk (fun _ => Iff.rfl) (hEll.mono_set hDom) (hLip.mono hDom)
    hEll₀ hLip₀ ha hAk hw huv W F hW hu
  let O : Opens E := ⟨shiftedFlatHalfBallOpen k c (r / 4), isOpen_shiftedFlatHalfBallOpen k c (r / 4)⟩
  have hO : O ≤ (Ω ⊓ V₁) ⊓ V₂ := fun x hx =>
    ⟨⟨⟨ball_subset_ball (by linarith : r / 4 ≤ r) hx.1, hx.2⟩,
      ball_subset_ball (by linarith : r / 4 ≤ r / 2) hx.1⟩, hx.1⟩
  have hΩ₂ : (Ω ⊓ V₁) ⊓ V₂ ≤ Ω :=
    (inf_le_left : (Ω ⊓ V₁) ⊓ V₂ ≤ Ω ⊓ V₁).trans inf_le_left
  let Z' := Wkp.restrictL hO 4 Z
  have hZu : (Wkp.value 4 Z' : E → ℝ) =ᵐ[volume.restrict (O : Set E)] (W1p.value u : E → ℝ) := by
    have hZ₀ : (Wkp.value 4 Z' : E → ℝ) =ᵐ[volume.restrict (O : Set E)] (Wkp.value 4 Z : E → ℝ) :=
      Wkp.value_restrictL_ae hO 4 Z
    have hZ₁ : (Wkp.value 4 Z : E → ℝ) =ᵐ[volume.restrict (O : Set E)] (W1p.value u : E → ℝ) :=
      hZ ▸ ae_restrict_of_ae_restrict_of_subset hO (W1p.value_restrictL_ae hΩ₂ u)
    exact hZ₀.trans hZ₁
  have hZg : (Wkp.value 4 Z' : E → ℝ) =ᵐ[volume.restrict (O : Set E)] (W1p.value w.val : E → ℝ) :=
    hZu.trans (ae_restrict_of_ae_restrict_of_subset (hO.trans hΩ₂) huv.symm)
  obtain ⟨J, hJ⟩ := exists_shiftedFlatHalfBall_dirichletJet_of_W4 hα hα₁ k c hc (by positivity) Z' w hZg
  exact ⟨J, hJ.trans hZu⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_shiftedFlatHalfBall_dirichletJet_of_weak_H2
