import SurfaceCharts
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.Boundary.Orientation

noncomputable section

open Set Function Filter
open scoped ContDiff Manifold Topology BigOperators

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

local notation "HS" => (𝓡∂ 2)
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanHalfSpace 2

private def normalRead (z : M) : M → ℝ :=
  EuclideanSpace.proj (0 : Fin 2) ∘ extChartAt HS z

omit [IsManifold HS ∞ M] in
private theorem normalRead_nonneg (z x : M) : 0 ≤ normalRead z x :=
  ((chartAt H z) x).property

private theorem normalRead_smoothAt {z x : M} (hx : x ∈ (chartAt H z).source) :
    ContMDiffAt HS 𝓘(ℝ) ∞ (normalRead z) x :=
  (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).contMDiff.contMDiffAt.comp x
    (contMDiffAt_extChartAt' hx)

private theorem normalRead_deriv_neg {z x : M} (hx : x ∈ (chartAt H z).source)
    (v : TangentSpace HS x) (hv : TauCeti.IsOutwardPointing (n := 1) x v) :
    mvfderiv HS (normalRead z) x v < 0 := by
  have one : IsManifold HS 1 M := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hChart : x ∈ (extChartAt HS z).source := by simpa only [extChartAt_source] using hx
  have hOut := (TauCeti.isOutwardPointing_iff_tangentCoordChange hv.1 hChart v).mp hv
  unfold normalRead
  rw [(EuclideanSpace.proj (0 : Fin 2)).mvfderiv_comp_apply
    (I := HS) (mdifferentiableAt_extChartAt hx)]
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply, (hasMFDerivAt_extChartAt (I := HS) hx).mfderiv, mfderiv_chartAt_eq_tangentCoordChange hx]
  exact hOut

omit [IsManifold HS ∞ M] in
private theorem mvfderiv_sum_apply {x : M} (v : TangentSpace HS x)
    (g : ι → M → ℝ) (hg : ∀ i, MDifferentiableAt HS 𝓘(ℝ) (g i) x) (s : Finset ι) :
    mvfderiv HS (fun y => ∑ i ∈ s, g i y) x v = ∑ i ∈ s, mvfderiv HS (g i) x v := by
  classical
  have hs (t : Finset ι) : MDifferentiableAt HS 𝓘(ℝ) (fun y => ∑ i ∈ t, g i y) x := by
    induction t using Finset.induction_on with
    | empty => simpa using (mdifferentiableAt_const (c := (0 : ℝ)))
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      change MDifferentiableAt HS 𝓘(ℝ) (g i + fun y => ∑ j ∈ t, g j y) x
      exact (hg i).add ih
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mvfderiv_const, zero_apply]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, mvfderiv_fun_add (hg i) (hs s),
      add_apply, ih]

/-- A finite smooth partition in standard half-space charts gives a
global defining function whose derivative is negative along every
outward-pointing boundary vector. -/
theorem exists_boundaryDefiningFunction_of_partition [Fintype ι]
    (z : ι → M) (ρ : SmoothPartitionOfUnity ι HS M univ)
    (hρ : ρ.IsSubordinate (fun i => (chartAt H (z i)).source)) :
    ∃ f : M → ℝ, ContMDiff HS 𝓘(ℝ) ∞ f ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, 0 < f x ↔ x ∈ (𝓡∂ 2).interior M) ∧
      ∀ x (v : TangentSpace HS x), TauCeti.IsOutwardPointing (n := 1) x v →
        mvfderiv HS f x v < 0 := by
  classical
  let t (i : ι) := normalRead (z i)
  let g (i : ι) (x : M) := ρ i x * t i x
  let f (x : M) := ∑ i, g i x
  have hts (i : ι) (x : M) (hx : x ∈ tsupport (ρ i)) :
      ContMDiffAt HS 𝓘(ℝ) ∞ (t i) x := normalRead_smoothAt (hρ i hx)
  have hg (i : ι) : ContMDiff HS 𝓘(ℝ) ∞ (g i) := ρ.contMDiff_smul (hts i)
  have hf : ContMDiff HS 𝓘(ℝ) ∞ f := by
    simpa only [f, g, t, finsum_eq_sum_of_fintype, smul_eq_mul] using
      ρ.contMDiff_finsum_smul hts
  have hgN (i : ι) (x : M) : 0 ≤ g i x := mul_nonneg (ρ.nonneg i x) (normalRead_nonneg _ _)
  have hzero (i : ι) {x : M} (hx : x ∈ tsupport (ρ i)) :
      x ∉ (𝓡∂ 2).interior M ↔ t i x = 0 := by
    change ¬(𝓡∂ 2).IsInteriorPoint x ↔ t i x = 0
    rw [← (𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x]
    exact surfaceBoundaryPoint_iff_chart_zero (chart_mem_atlas H (z i)) (hρ i hx)
  refine ⟨f, hf, fun x => Finset.sum_nonneg (fun i _ => hgN i x), ?_, ?_⟩
  · intro x
    constructor
    · intro hpos
      by_contra hxi
      have hz (i : ι) : g i x = 0 := by
        by_cases hs : x ∈ tsupport (ρ i)
        · change ρ i x * t i x = 0
          rw [(hzero i hs).mp hxi, mul_zero]
        · change ρ i x * t i x = 0
          rw [image_eq_zero_of_notMem_tsupport hs, zero_mul]
      simp only [f, hz, Finset.sum_const_zero, lt_irrefl] at hpos
    · intro hxi
      obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ x)
      have hs : x ∈ tsupport (ρ i) := subset_tsupport _ hi.ne'
      have hpos : 0 < t i x := lt_of_le_of_ne (normalRead_nonneg _ _) (by
        intro hh
        exact ((hzero i hs).mpr hh.symm) hxi)
      exact (mul_pos hi hpos).trans_le (Finset.single_le_sum
        (f := fun j => g j x) (fun j _ => hgN j x) (Finset.mem_univ i))
  · intro x v hv
    have hxi : x ∉ (𝓡∂ 2).interior M := ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).mp hv.1
    have hWeighted (i : ι) (hs : x ∈ tsupport (ρ i)) :
        mvfderiv HS (g i) x v = ρ i x * mvfderiv HS (t i) x v := by
      have hdρ : MDifferentiableAt HS 𝓘(ℝ) (ρ i) x := (ρ i).contMDiff.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
      have hdt := (hts i x hs).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
      change mvfderiv HS (fun y => ρ i y * t i y) x v = _
      rw [mvfderiv_fun_mul hdρ hdt, add_apply, smul_apply, smul_apply,
        (hzero i hs).mp hxi]
      simp only [smul_eq_mul, zero_mul, add_zero]
    have hDer (i : ι) : mvfderiv HS (g i) x v ≤ 0 := by
      by_cases hs : x ∈ tsupport (ρ i)
      · rw [hWeighted i hs]
        exact mul_nonpos_of_nonneg_of_nonpos (ρ.nonneg i x) (normalRead_deriv_neg (hρ i hs) v hv).le
      · have hn : ∀ᶠ y in 𝓝 x, y ∈ (tsupport (ρ i))ᶜ :=
          (isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds hs
        have he : g i =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := hn.mono fun y hy => by
          change ρ i y * t i y = 0
          rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
        rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply, he.mfderiv_eq]
        simp only [mfderiv_const, ContinuousLinearMap.comp_zero, zero_apply]
        change (0 : ℝ) ≤ 0
        exact le_rfl
    obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ x)
    have hs : x ∈ tsupport (ρ i) := subset_tsupport _ hi.ne'
    have hstrict : mvfderiv HS (g i) x v < 0 := by
      rw [hWeighted i hs]
      exact mul_neg_of_pos_of_neg hi (normalRead_deriv_neg (hρ i hs) v hv)
    change mvfderiv HS (fun y => ∑ i, g i y) x v < 0
    rw [mvfderiv_sum_apply v g (fun i => (hg i).contMDiffAt.mdifferentiableAt (by simp))]
    have hlt := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun j => mvfderiv HS (g j) x v) (g := fun _ => (0 : ℝ))
      (fun j _ => hDer j) ⟨i, Finset.mem_univ i, hstrict⟩
    simpa only [Finset.sum_const_zero] using hlt

/-- Compactness supplies the finite standard-chart partition used for the
boundary defining function. -/
theorem exists_surfaceBoundaryDefiningFunction [T2Space M] [CompactSpace M] :
    ∃ f : M → ℝ, ContMDiff HS 𝓘(ℝ) ∞ f ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, 0 < f x ↔ x ∈ (𝓡∂ 2).interior M) ∧
      ∀ x (v : TangentSpace HS x), TauCeti.IsOutwardPointing (n := 1) x v →
        mvfderiv HS f x v < 0 := by
  classical
  have hcover : (univ : Set M) ⊆ ⋃ z : M, (chartAt H z).source :=
    fun x _ => mem_iUnion_of_mem x (mem_chart_source H x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun z : M => (chartAt H z).source)
    (fun z => (chartAt H z).open_source) hcover
  have hs' : (univ : Set M) ⊆ ⋃ i : s, (chartAt H i.val).source := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨his, hx'⟩ := mem_iUnion.mp hi
    exact mem_iUnion_of_mem ⟨i, his⟩ hx'
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate HS isClosed_univ
    (fun i : s => (chartAt H i.val).source) (fun i => (chartAt H i.val).open_source) hs'
  exact exists_boundaryDefiningFunction_of_partition Subtype.val ρ hρ

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceBoundaryDefiningFunction
