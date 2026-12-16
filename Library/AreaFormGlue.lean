import AreaFormRayPullback
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff Topology Bundle

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- A finite smooth cover by positive-ray-compatible area forms orients
the whole manifold. The partition sum belongs to every local positive
ray at every point of its domain. -/
theorem AreaFormOn.glueFinite {ι : Type*} [Fintype ι]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : (univ : Set X) ⊆ ⋃ i, U i)
    (A : ∀ i, AreaFormOn I X (U i))
    (hoverlap : ∀ i j x, x ∈ U i → x ∈ U j → SameOrientation ((A i).form x) ((A j).form x)) :
    ∃ G : AreaFormOn I X univ, ∀ i x, x ∈ U i → SameOrientation (G.form x) ((A i).form x) := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU hcov
  let T (i : ι) (x : X) := ρ i x • (A i).form x
  let Q (x : X) := ∑ i, T i x
  have hT (i : ι) : ContMDiff I (I.prod 𝓘(ℝ, BilinearModel E)) ∞
      (fun x ↦ TotalSpace.mk' (BilinearModel E) x (T i x)) :=
    (ρ i).contMDiff.contMDiffOn.smul_section_of_tsupport (hU i) (hρ i) (A i).smooth
  have hQ : ContMDiff I (I.prod 𝓘(ℝ, BilinearModel E)) ∞
      (fun x ↦ TotalSpace.mk' (BilinearModel E) x (Q x)) :=
    ContMDiff.sum_section (fun i _ ↦ hT i)
  have hclass (j : ι) (x : X) (hx : x ∈ U j) : SameOrientation (Q x) ((A j).form x) := by
    have hfac (i : ι) : ∃ a : ℝ, 0 < a ∧ T i x = (ρ i x * a) • (A j).form x := by
      by_cases hi : x ∈ U i
      · obtain ⟨a, ha, he⟩ := hoverlap i j x hi hx
        exact ⟨a, ha, by rw [show T i x = ρ i x • (A i).form x from rfl, he, mul_smul]⟩
      · have h0 : ρ i x = 0 := image_eq_zero_of_notMem_tsupport (fun hh ↦ hi (hρ i hh))
        refine ⟨1, one_pos, ?_⟩
        ext v w
        simp only [T, h0, smul_apply, smul_eq_mul, zero_mul]
    choose a ha hTa using hfac
    have hpos : 0 < ∑ i, ρ i x * a i := by
      obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ x)
      exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (ρ.nonneg i x) (ha i).le)
        ⟨i, Finset.mem_univ _, mul_pos hi (ha i)⟩
    refine ⟨∑ i, ρ i x * a i, hpos, ?_⟩
    change ∑ i, T i x = _
    simp_rw [hTa]
    exact (Finset.sum_smul (f := fun i ↦ ρ i x * a i) (s := Finset.univ) (x := (A j).form x)).symm
  have hidx (x : X) : ∃ i, x ∈ U i := mem_iUnion.mp (hcov (mem_univ x))
  let G : AreaFormOn I X univ :=
    { form := Q
      smooth := hQ.contMDiffOn
      skew := by
        intro x _ v w
        obtain ⟨i, hi⟩ := hidx x
        obtain ⟨a, ha, he⟩ := hclass i x hi
        rw [he]
        change a * (A i).form x v w = -(a * (A i).form x w v)
        rw [(A i).skew x hi v w, mul_neg]
      nonzero := by
        intro x _ hzero
        obtain ⟨i, hi⟩ := hidx x
        obtain ⟨a, ha, he⟩ := hclass i x hi
        apply (A i).nonzero x hi
        ext v w
        have hh := congrArg (fun L : BilinearFiber I x ↦ L v w) (he.symm.trans hzero)
        change a * (A i).form x v w = 0 at hh
        exact (mul_eq_zero.mp hh).resolve_left ha.ne' }
  exact ⟨G, hclass⟩

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.AreaFormOn.glueFinite
