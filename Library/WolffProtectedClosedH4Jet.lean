import WolffClosedH4JetCover
import WolffPhysicalH4JetReadout

noncomputable section

set_option maxHeartbeats 2200000

open Function Set Filter MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)

private theorem exists_glued_open_discRead
    {V : Opens E} {h : ℝ} {ι : Type*} [Fintype ι]
    (Q : WolffAffineRemainderCover V h ι) (f : ι → E → ℝ) (w : E → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Q.phys i))
    (hagree : ∀ i j, EqOn (f i) (f j) ((Q.phys i : Set E) ∩ Q.phys j))
    (hw : ∀ i, w =ᵐ[(Vol).restrict (Q.phys i)] f i) :
    ∃ g : E → ℝ, ContinuousOn g V ∧ w =ᵐ[(Vol).restrict V] g ∧
      ∀ i, EqOn g (f i) (Q.phys i) := by
  classical
  have hVU : (V : Set E) = ⋃ i, (Q.phys i : Set E) := by
    rw [← Opens.coe_iSup, Q.covers]
  have hchoice (x : E) (hx : x ∈ V) : ∃ i, x ∈ Q.phys i := by
    change x ∈ (V : Set E) at hx
    rw [hVU] at hx
    exact mem_iUnion.mp hx
  let g (x : E) : ℝ := if hx : x ∈ V then f (hchoice x hx).choose x else 0
  have hg (i : ι) : EqOn g (f i) (Q.phys i) := by
    intro x hx
    have hxV := Q.phys_le i hx
    have hgi := (hchoice x hxV).choose_spec
    simpa only [g, dite_eq_left hxV] using hagree (hchoice x hxV).choose i ⟨hgi, hx⟩
  refine ⟨g, ?_, ?_, hg⟩
  · rw [hVU, continuousOn_iUnion_iff_of_isOpen (fun i => (Q.phys i).isOpen)]
    exact fun i => (hf i).congr (hg i)
  · rw [hVU]
    exact (ae_restrict_iUnion_iff _ _).2 fun i => (hw i).trans
      ((ae_restrict_mem (Q.phys i).isOpen.measurableSet).mono fun x hx => (hg i hx).symm)

/-- Every point of the original closed chart lies in an open full disc.
The first jet glues on the ambient open union and then restricts to the
original closure, with a uniform bound and exact weak derivative reads. -/
theorem exists_protected_closedH4Jet_of_fullDisc_cover (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {V Ω : Opens E} {h : ℝ} {ι : Type*} [Fintype ι], 0 < h →
      ∀ (hΩ : Ω ≤ V), closure (Ω : Set E) ⊆ V →
      ∀ (Q : WolffAffineRemainderCover V h ι),
        (∀ i, Q.rescaled i = discHalfDiscModel 0 2 false) → Q.overlap ≤ N →
      ∀ u : ChartH V 4,
      ∃ J : PhysicalClosedH4Jet Ω h (Wkp.restrictL hΩ 4 u),
        ∀ x, ‖J.scaledDisplacement x‖ ≤ C * normalizedChartNorm h 4 u := by
  have hJet := exists_physicalClosedH4Jets_on_affine_discCover 0
    (by norm_num : (0 : ℝ) < 2) N
  let C := hJet.choose
  have hC := hJet.choose_spec.1
  refine ⟨C, hC, ?_⟩
  intro V Ω h ι _ hh hΩ hclosed Q hshape hN u
  have hL := hJet.choose_spec.2 (Ω := V) (h := h) (ι := ι) hh Q (fun _ => false) hshape hN u
  let F := hL.choose
  have hF := hL.choose_spec
  let f (i : ι) : E → ℝ := closedJetExtend (F i).value
  let d (j : Fin 2) (i : ι) : E → ℝ := closedJetExtend ((F i).scaledDerivative j)
  obtain ⟨g, hg, hgv, hgF⟩ := exists_glued_open_discRead Q f (Wkp.value 4 u)
    (fun i => (continuousOn_closedJetExtend_closure (F i).continuous_value).mono subset_closure)
    (fun i j => ((F i).agree_on_closure_overlap (F j)).1.mono subset_closure)
    (fun i => (F i).value_ae)
  have hD (j : Fin 2) := exists_glued_open_discRead Q (d j)
    (fun x => h * chartDirectionalRead 3 (chartAxis j) u x)
    (fun i => (continuousOn_closedJetExtend_closure ((F i).continuous_scaledDerivative j)).mono subset_closure)
    (fun i l => (((F i).agree_on_closure_overlap (F l)).2 j).mono subset_closure)
    (fun i => (F i).scaledDerivative_ae j)
  choose G hG hGd hGF using hD
  let v (x : closure (Ω : Set E)) : ℝ := g x
  let D (j : Fin 2) (x : closure (Ω : Set E)) : ℝ := G j x
  have hve : g =ᵐ[(Vol).restrict Ω] closedJetExtend v :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx =>
      (closedJetExtend_apply_of_mem v ⟨x, subset_closure hx⟩).symm
  have hDe (j : Fin 2) : G j =ᵐ[(Vol).restrict Ω] closedJetExtend (D j) :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx =>
      (closedJetExtend_apply_of_mem (D j) ⟨x, subset_closure hx⟩).symm
  let J : PhysicalClosedH4Jet Ω h (Wkp.restrictL hΩ 4 u) :=
    { value := v
      scaledDerivative := D
      continuous_value := continuousOn_iff_continuous_domRestrict.mp (hg.mono hclosed)
      continuous_scaledDerivative := fun j =>
        continuousOn_iff_continuous_domRestrict.mp ((hG j).mono hclosed)
      value_ae := (Wkp.value_restrictL_ae hΩ 4 u).trans
        (Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hΩ hgv) hve)
      scaledDerivative_ae := fun j => by
        have he := (chartDirectionalRead_restrictL_ae hΩ 3 (chartAxis j) u).mono
          (fun _ hx => congrArg (h * ·) hx)
        exact Filter.EventuallyEq.trans he (Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hΩ (hGd j)) (hDe j)) }
  refine ⟨J, fun x => (J.norm_scaledDisplacement_le x).trans ?_⟩
  have hx := hclosed x.property
  have hxU : (x : E) ∈ ⋃ i, (Q.phys i : Set E) := by
    rw [← Opens.coe_iSup, Q.covers]
    exact hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
  let y : closure (Q.phys i : Set E) := ⟨x, subset_closure hi⟩
  have hv' : J.value x = (F i).value y :=
    (hgF i hi).trans (closedJetExtend_apply_of_mem (F i).value y)
  have hd' (j : Fin 2) : J.scaledDerivative j x = (F i).scaledDerivative j y :=
    (hGF j i hi).trans (closedJetExtend_apply_of_mem ((F i).scaledDerivative j) y)
  simp only [hv', hd']
  exact hF i y

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_protected_closedH4Jet_of_fullDisc_cover
