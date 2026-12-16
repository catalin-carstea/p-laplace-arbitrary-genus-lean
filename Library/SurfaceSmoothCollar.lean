import SurfaceInwardLocalFlowInverse
import SurfaceSmoothCollarAssembly
import BoundaryIntegralCurveUniqueness

noncomputable section

open Bundle Filter Function Set Manifold
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev HalfLine := EuclideanHalfSpace 1

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  ↥((𝓡∂ 2).boundary M)
set_option quotPrecheck false in
local notation "BP" => ((𝓡 1).prod (𝓡∂ 1))

/-- The full smooth collar of the bordered surface, with the normalized
defining function as its time coordinate. -/
theorem exists_surfaceSmoothCollar_withDefiningFunction [Nonempty (Bd M)] :
    ∃ (f : M → ℝ) (ε : ℝ) (e : PartialDiffeomorph BP HS (Bd M × HalfLine) M ∞),
      ContMDiff HS 𝓘(ℝ) ∞ f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, 0 < f x ↔ x ∈ (𝓡∂ 2).interior M) ∧ 0 < ε ∧
      e.source = (univ : Set (Bd M)) ×ˢ TauCeti.EuclideanHalfSpace.normalIio ε ∧
      (𝓡∂ 2).boundary M ⊆ e.target ∧
      (∀ x : Bd M, e (x, 0) = (x : M)) ∧
      ∀ q ∈ e.source, f (e q) = q.2.val 0 := by
  classical
  obtain ⟨f, hf, hfn, hfi, hneg⟩ := exists_surfaceBoundaryDefiningFunction (M := M)
  obtain ⟨X, U, hX, hU, hBU, hunit, -⟩ := exists_surfaceInwardNormalizedField hf hneg
  let B := (𝓡∂ 2).boundary M
  choose A δ Φ hA hai hδ hInv hΦ hcurves using
    (fun a : B ↦ exists_surfaceInwardLocalFlow_withInverse a.property hf hneg hX hU (hBU a.property) hunit)
  let strip (i : B) := A i ×ˢ TauCeti.EuclideanHalfSpace.normalIio (δ i)
  have hstrip (i : B) : IsOpen (strip i) :=
    (hA i).prod (TauCeti.EuclideanHalfSpace.isOpen_normalIio _)
  let W := ⋃ i : B, strip i
  have hW : IsOpen W := isOpen_iUnion hstrip
  have hcompat {i j : B} {q : M × HalfLine} (hi : q ∈ strip i) (hj : q ∈ strip j) :
      Φ i q.1 (q.2.val 0) = Φ j q.1 (q.2.val 0) := by
    obtain ⟨hi0, hic, -⟩ := hcurves i q.1 hi.1
    obtain ⟨hj0, hjc, -⟩ := hcurves j q.1 hj.1
    have ht : q.2.val 0 ∈ Ico 0 (min (δ i) (δ j)) :=
      ⟨q.2.property, lt_min hi.2 hj.2⟩
    have hi' : Ico 0 (min (δ i) (δ j)) ⊆ Ico 0 (δ i) :=
      fun _ h ↦ ⟨h.1, h.2.trans_le (min_le_left _ _)⟩
    have hj' : Ico 0 (min (δ i) (δ j)) ⊆ Ico 0 (δ j) :=
      fun _ h ↦ ⟨h.1, h.2.trans_le (min_le_right _ _)⟩
    exact (hic.mono hi').eqOn_of_isPreconnected_with_boundary
      (hjc.mono hj') (convex_Ico _ _).isPreconnected ⟨le_rfl, lt_min (hδ i) (hδ j)⟩
      (fun _ _ ↦ (hX.contMDiffAt.of_le (by simp))) (hi0.trans hj0.symm) ht
  let Flow (q : M × HalfLine) : M :=
    if h : q ∈ W then Φ (mem_iUnion.mp h).choose q.1 (q.2.val 0) else q.1
  have hFlow (i : B) {q : M × HalfLine} (hq : q ∈ strip i) :
      Flow q = Φ i q.1 (q.2.val 0) := by
    have h : q ∈ W := mem_iUnion_of_mem i hq
    simp only [Flow, dite_eq_left h]
    exact hcompat (mem_iUnion.mp h).choose_spec hq
  let incl (q : Bd M × HalfLine) : M × HalfLine := (q.1, q.2)
  have hcont : Continuous incl := continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd
  let Collar := Flow ∘ incl
  let V := incl ⁻¹' W
  have hV : IsOpen V := hW.preimage hcont
  have hbase (x : Bd M) : ((x : M), (0 : HalfLine)) ∈ strip x :=
    ⟨hai x, TauCeti.EuclideanHalfSpace.zero_mem_normalIio (hδ x)⟩
  have hzero (x : Bd M) : Collar (x, 0) = (x : M) := by
    exact (hFlow x (hbase x)).trans (by simpa only [incl, TauCeti.EuclideanHalfSpace.val_zero_apply] using (hcurves x x (hai x)).1)
  have hLocal (x : Bd M) : IsLocalDiffeomorphAt BP HS ∞ Collar (x, 0) := by
    apply isLocalDiffeomorphAt_congr_germ (hInv x)
    have hnear : ∀ᶠ y in 𝓝 (x, 0), incl y ∈ strip x :=
      hcont.continuousAt.eventually ((hstrip x).mem_nhds (hbase x))
    filter_upwards [hnear] with y hy
    exact hFlow x hy
  have hRead (y : Bd M × HalfLine) (hy : y ∈ V) : f (Collar y) = y.2.val 0 := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    have hfy : f y.1 = 0 := by
      apply le_antisymm _ (hfn y.1)
      exact le_of_not_gt (fun h ↦ ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint (y.1 : M)).mp
        y.1.property ((hfi y.1).mp h))
    change f (Flow (incl y)) = y.2.val 0
    rw [hFlow i hi]
    simpa [incl, hfy] using (hcurves i y.1 hi.1).2.2 (y.2.val 0) ⟨y.2.property, hi.2⟩
  obtain ⟨ε, hε, e, he, heB, he0, heRead⟩ :=
    exists_surfaceSmoothCollar_of_localProduct hzero hLocal hV
      (fun x ↦ mem_iUnion_of_mem x (hbase x)) hRead
  exact ⟨f, ε, e, hf, hfn, hfi, hε, he, heB, he0, heRead⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceSmoothCollar_withDefiningFunction
