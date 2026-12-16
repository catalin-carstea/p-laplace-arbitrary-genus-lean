import WolffDevelopingWindowAtlas
import WolffProtectedDiscCover

noncomputable section

set_option maxHeartbeats 2000000

open Function Set Filter MeasureTheory Metric TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Replace the chart windows of the solving region by surrounding full-disc
unions. The union is an open physical neighborhood in the allowed sheet
region, and the two atlases read the identical inverse branch on every
original window. -/
theorem exists_protected_fullDisc_developingAtlas
    {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι]
    (μ : Measure M) (κ : M → E) (hκ : Measurable κ)
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (hArea : ∀ i, Measure.map (e i).symm ((volume : Measure E).restrict (e i).target) =
      μ.restrict (e i).source)
    (D G : Opens M) (hD : Nonempty D)
    (Ω W : ι → Opens E) (K : ι → Set E)
    (hK : ∀ i, IsCompact (K i))
    (hΩK : ∀ i, (Ω i : Set E) ⊆ K i)
    (hKW : ∀ i, K i ⊆ W i)
    (hW : ∀ i, (W i : Set E) ⊆ (e i).target)
    (hG : ∀ i, (e i).symm '' (W i : Set E) ⊆ G)
    (hDcover : (D : Set M) = ⋃ i, (e i).symm '' (Ω i : Set E))
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (hA : ∀ i x, x ∈ Ω i → (A.read i x : M) = (e i).symm x) :
    ∃ N : ℕ, ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ {h : ℝ}, 0 < h → h ≤ h₀ →
      ∃ (S : ι → Finset E) (V : ι → Opens E) (D' : Opens M) (hsub : D ≤ D'),
        D' ≤ G ∧ (∀ i, (↑(S i) : Set E) ⊆ K i ∧ Ω i ≤ V i ∧
          closure (Ω i : Set E) ⊆ V i ∧ K i ⊆ V i ∧ V i ≤ W i) ∧
        (∀ i, ∃ Q : WolffAffineRemainderCover (V i) h (↥(↑(S i) : Set E)),
          Q.center = Subtype.val ∧ (∀ j, Q.rescaled j = discHalfDiscModel 0 2 false) ∧ Q.overlap ≤ N) ∧
        ∃ B : DevelopingScalarAtlas (developingSubdomainMeasure μ D') V,
          ∀ i x, x ∈ Ω i → B.read i x = ⟨(A.read i x : M), hsub (A.read i x).property⟩ := by
  classical
  choose Ns ts ht hQ using fun i => exists_protected_fullDisc_cover (hK i) (hKW i)
  obtain ⟨t, ht₀, htall⟩ : ∃ t : ℝ, 0 < t ∧ ∀ i, t ≤ ts i := by
    have hopen : IsOpen (⋂ i, Iio (ts i)) := isOpen_iInter_of_finite fun _ => isOpen_Iio
    have hz : (0 : ℝ) ∈ ⋂ i, Iio (ts i) := mem_iInter.mpr ht
    obtain ⟨δ, hδ, hδall⟩ := Metric.isOpen_iff.mp hopen 0 hz
    have htball : δ / 2 ∈ ball (0 : ℝ) δ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    exact ⟨δ / 2, half_pos hδ, fun i => le_of_lt (mem_iInter.mp (hδall htball) i)⟩
  let N := ∑ i, Ns i
  refine ⟨N, t, ht₀, ?_⟩
  intro h hh hht
  choose S V hSK hKV hVW hcover using fun i => hQ i hh (hht.trans (htall i))
  have hVT (i : ι) : (V i : Set E) ⊆ (e i).target :=
    (show (V i : Set E) ⊆ W i from hVW i).trans (hW i)
  let D' : Opens M := ⟨⋃ i, (e i).symm '' (V i : Set E),
    isOpen_iUnion fun i => (e i).isOpen_image_symm_of_subset_target (V i).isOpen (hVT i)⟩
  have hD' : (D' : Set M) = ⋃ i, (e i).symm '' (V i : Set E) := rfl
  have hΩV (i : ι) : Ω i ≤ V i := (hΩK i).trans (hKV i)
  have hsub : D ≤ D' := by
    change (D : Set M) ⊆ (D' : Set M)
    rw [hDcover, hD']
    exact iUnion_mono fun i => image_mono (hΩV i)
  have hnonempty : Nonempty D' :=
    hD.map fun x : ↥D => ⟨(x : M), hsub x.property⟩
  have hD'G : D' ≤ G := by
    change (⋃ i, (e i).symm '' (V i : Set E)) ⊆ G
    exact iUnion_subset fun i => (image_mono (hVW i)).trans (hG i)
  obtain ⟨B, hB⟩ := exists_developingAtlas_on_window_union μ κ hκ e V hVT he hArea D' hnonempty hD'
  have hClosure (i : ι) : closure (Ω i : Set E) ⊆ V i :=
    (closure_minimal (hΩK i) (hK i).isClosed).trans (hKV i)
  refine ⟨S, V, D', hsub, hD'G, fun i => ⟨hSK i, hΩV i, hClosure i, hKV i, hVW i⟩, ?_, B, ?_⟩
  · intro i
    obtain ⟨Q, hCenter, hShape, hN⟩ := hcover i
    refine ⟨Q, hCenter, hShape, hN.trans ?_⟩
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · intro i x hx
    apply Subtype.ext
    exact (hB i x (hΩV i hx)).trans (hA i x hx).symm

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_protected_fullDisc_developingAtlas
