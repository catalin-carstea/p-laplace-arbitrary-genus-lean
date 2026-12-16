import WolffPhysicalClosedH4Jet
import WolffSurfaceRemainderGraphBound

noncomputable section
set_option maxHeartbeats 950000

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual order-four weak graph has continuous first-jet readings on
all closed physical affine patches. One fixed model constant controls both
the value and the wavelength-scaled derivatives on the cover. -/
theorem exists_physicalClosedH4Jets_on_affine_discCover
    (axis : Fin 2) {radius : ℝ} (hradius : 0 < radius) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens E} {h : ℝ} {ι : Type*} [Fintype ι],
      0 < h → ∀ (Q : WolffAffineRemainderCover Ω h ι) (boundary : ι → Bool),
      (∀ i, Q.rescaled i = discHalfDiscModel axis radius (boundary i)) →
      Q.overlap ≤ N → ∀ u : ChartH Ω 4,
      ∃ J : ∀ i, PhysicalClosedH4Jet (Q.phys i) h u,
        ∀ i x, ‖(J i).value x‖ + ∑ j, ‖(J i).scaledDerivative j x‖ ≤
          C * normalizedChartNorm h 4 u := by
  have h₀ := exists_discHalfDisc_closedH4Jet axis hradius
  let C := h₀.choose
  have hC := h₀.choose_spec.1
  have hModel := h₀.choose_spec.2
  refine ⟨C * Real.sqrt (N : ℝ), mul_nonneg hC (Real.sqrt_nonneg _), ?_⟩
  intro Ω h ι _ hh Q boundary hshape hN u
  have hRead (i : ι) := exists_affineWkpRead (Q.center i) h hh.ne' (Q.image i) 4
    (Wkp.restrictL (Q.phys_le i) 4 u)
  let w (i : ι) := (hRead i).choose
  have hw (i : ι) := (hRead i).choose_spec
  have hSq := sum_normalized_reads_sq hh Q 4 u w hw
  have hq : (Q.overlap : ℝ) ≤ N := by exact_mod_cast hN
  have hNorm (i : ι) : ‖w i‖ ≤ Real.sqrt (N : ℝ) * normalizedChartNorm h 4 u := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (normalizedChartNorm_nonneg hh 4 u))).1
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ))]
    exact ((Finset.single_le_sum (fun j _ => sq_nonneg ‖w j‖) (Finset.mem_univ i)).trans hSq).trans
      (mul_le_mul_of_nonneg_right hq (sq_nonneg _))
  have hPatch (i : ι) : ∃ F : PhysicalClosedH4Jet (Q.phys i) h u, ∀ x,
      ‖F.value x‖ + ∑ j, ‖F.scaledDerivative j x‖ ≤ C * normalizedChartNorm h 4 u * Real.sqrt (N : ℝ) := by
    have hM : ∀ w' : ChartH (Q.rescaled i) 4, ∃ J : ClosedH4Jet (Q.rescaled i) w',
        ∀ x, ‖J.value x‖ + ∑ j, ‖J.axisDerivative j x‖ ≤ C * ‖w'‖ := by
      rw [hshape i]
      exact hModel (boundary i)
    let J := (hM (w i)).choose
    have hJ := (hM (w i)).choose_spec
    have hP := exists_physicalClosedH4Jet_of_affine (Q.phys_le i) (Q.center i) hh
      (Q.image i) u (w i) (hw i) J hJ
    let F := hP.choose
    have hF := hP.choose_spec
    refine ⟨F, fun x => (hF x).trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (hNorm i) hC).trans_eq (by ring)
  refine ⟨fun i => (hPatch i).choose, ?_⟩
  intro i x
  exact ((hPatch i).choose_spec x).trans_eq (by ring)

/-- On one fixed adapted chart of a compatible surface graph, each closed
patch displacement is bounded by the same normalized surface norm. -/
theorem exists_closed_scaledDisplacement_read_on_chart
    {M ι : Type*} [MeasurableSpace M] [Fintype ι] {μ : Measure M} {Ω : ι → Opens E}
    {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}
    (axis : Fin 2) {radius : ℝ} (hradius : 0 < radius) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ} {β : Type*} [Fintype β], 0 < h →
      ∀ (i : ι) (Q : WolffAffineRemainderCover (Ω i) h β) (boundary : β → Bool),
      (∀ j, Q.rescaled j = discHalfDiscModel axis radius (boundary j)) →
      Q.overlap ≤ N → ∀ u : ChartSobolevGraph Ω 4 J,
      ∃ F : ∀ j, PhysicalClosedH4Jet (Q.phys j) h (u.val.2 i),
        ∀ j x, ‖(F j).scaledDisplacement x‖ ≤ C * normalizedSurfaceGraphNorm h u := by
  have h₀ := exists_physicalClosedH4Jets_on_affine_discCover axis hradius N
  let C := h₀.choose
  have hC := h₀.choose_spec.1
  refine ⟨C, hC, ?_⟩
  intro h β _ hh i Q boundary hshape hN u
  have hF := h₀.choose_spec.2 (Ω := Ω i) (h := h) (ι := β) hh Q boundary hshape hN (u.val.2 i)
  let F := hF.choose
  have hBound := hF.choose_spec
  refine ⟨F, fun j x => ?_⟩
  exact ((F j).norm_scaledDisplacement_le x).trans ((hBound j x).trans
    (mul_le_mul_of_nonneg_left (chartNorm_le_normalizedSurfaceGraphNorm hh u i) hC))

#print axioms exists_physicalClosedH4Jets_on_affine_discCover
#print axioms exists_closed_scaledDisplacement_read_on_chart
end PLaplaceGenus.Wolff
