import HalfSpaceLocalSmoothExtension
import SurfaceScalarExtensionFinite
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

open TauCeti.HalfSpaceExtension

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [HasContDiffBump (ℝ × E)]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) ∞ B]

set_option quotPrecheck false in
local notation "P" => (𝓘(ℝ).prod 𝓘(ℝ, E))

theorem exists_local_smoothExtension_slab {a : ℝ} (ha : 0 < a)
    (u : ℝ × B → ℝ) (hu : ContMDiffOn P 𝓘(ℝ) ∞ u (Ico 0 a ×ˢ univ)) (b : B) :
    ∃ (r : ℝ) (U : Set B) (g : ℝ × B → ℝ),
      0 < r ∧ r ≤ a ∧ IsOpen U ∧ b ∈ U ∧
      ContMDiffOn P 𝓘(ℝ) ∞ g (Ioo (-r) r ×ˢ U) ∧
      EqOn g u (Ico 0 r ×ˢ U) := by
  let c := chartAt E b
  let v : ℝ × E → ℝ := fun p ↦ u (p.1, c.symm p.2)
  have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target :=
    contMDiffOn_chart_symm
  have hpair : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) P ∞
      (fun p : ℝ × E ↦ (p.1, c.symm p.2)) (Ico 0 a ×ˢ c.target) :=
    contMDiff_fst.contMDiffOn.prodMk
      (hc.comp contMDiff_snd.contMDiffOn (fun _ hp ↦ hp.2))
  have hv : ContDiffOn ℝ ∞ v (Ico 0 a ×ˢ c.target) := by
    have h := hu.comp hpair (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffOn
  have hev : upperHalfSpace E ∩ (Iio a ×ˢ c.target) = Ico 0 a ×ˢ c.target := by
    ext p
    simp only [mem_inter_iff, mem_upperHalfSpace, mem_prod, mem_Iio, mem_Ico]
    exact and_assoc.symm
  have hbs : b ∈ c.source := mem_chart_source E b
  obtain ⟨w, hw, heq⟩ := exists_local_smoothExtension_halfSpace v
    (isOpen_Iio.prod c.open_target) (c b) ⟨ha, c.map_source hbs⟩ (by rw [hev]; exact hv)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp heq
  let r := min a ε
  let U := c.source ∩ c ⁻¹' Metric.ball (c b) ε
  have hU : IsOpen U := c.isOpen_inter_preimage Metric.isOpen_ball
  have hbU : b ∈ U := ⟨hbs, Metric.mem_ball_self hε⟩
  have hr : 0 < r := lt_min ha hε
  have hcoord : ContMDiffOn P 𝓘(ℝ, ℝ × E) ∞
      (fun p : ℝ × B ↦ (p.1, c p.2)) (Ioo (-r) r ×ˢ U) := by
    have hchart : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c c.source := contMDiffOn_chart
    have hprod : ContMDiffOn P (𝓘(ℝ).prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × B ↦ (p.1, c p.2)) (Ioo (-r) r ×ˢ U) :=
      contMDiff_fst.contMDiffOn.prodMk
        (hchart.comp contMDiff_snd.contMDiffOn (fun _ hp ↦ hp.2.1))
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hprod
  refine ⟨r, U, fun p ↦ w (p.1, c p.2), hr, min_le_left _ _, hU, hbU,
    hw.contMDiff.comp_contMDiffOn hcoord, ?_⟩
  intro p hp
  have hball : (p.1, c p.2) ∈ Metric.ball ((0 : ℝ), c b) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero,
      abs_of_nonneg hp.1.1]
    exact ⟨hp.1.2.trans_le (min_le_right _ _), Metric.mem_ball.mp hp.2.2⟩
  simpa only [v, c.left_inv hp.2.1] using hεsub hball hp.1.1


/-- Patching local extensions with a partition on the compact transverse
manifold produces one extension on a signed slab of uniform width. -/
theorem exists_smoothExtension_slab [T2Space B] [CompactSpace B] [Nonempty B]
    {a : ℝ} (ha : 0 < a) (u : ℝ × B → ℝ)
    (hu : ContMDiffOn P 𝓘(ℝ) ∞ u (Ico 0 a ×ˢ univ)) :
    ∃ (r : ℝ) (G : ℝ × B → ℝ), 0 < r ∧ r ≤ a ∧
      ContMDiffOn P 𝓘(ℝ) ∞ G (Ioo (-r) r ×ˢ univ) ∧
      EqOn G u (Ico 0 r ×ˢ univ) := by
  classical
  choose r U g hr hra hU hbU hg heq using exists_local_smoothExtension_slab ha u hu
  have hcover : (univ : Set B) ⊆ ⋃ b, U b := fun b _ ↦ mem_iUnion_of_mem b (hbU b)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have hs' : (univ : Set B) ⊆ ⋃ i : s, U i.val := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨his, hx'⟩ := mem_iUnion.mp hi
    exact mem_iUnion_of_mem ⟨i, his⟩ hx'
  have hne : s.Nonempty := by
    obtain ⟨b⟩ := ‹Nonempty B›
    obtain ⟨i, _⟩ := mem_iUnion.mp (hs' (mem_univ b))
    exact ⟨i.val, i.property⟩
  obtain ⟨i, hi, himin⟩ := s.exists_min_image r hne
  let R := r i
  have hR (j : s) : R ≤ r j.val := himin j.val j.property
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ
    (fun j : s ↦ U j.val) (fun j ↦ hU j.val) hs'
  let G (p : ℝ × B) : ℝ := ∑ j : s, ρ j p.2 * g j.val p
  refine ⟨R, G, hr i, hra i, ?_, ?_⟩
  · have hterm (j : s) :
        ContMDiffOn P 𝓘(ℝ) ∞ (fun p : ℝ × B ↦ ρ j p.2 * g j.val p)
          (Ioo (-R) R ×ˢ univ) := by
      intro p hp
      by_cases hps : p.2 ∈ tsupport (ρ j)
      · have hpU : p.2 ∈ U j.val := hρ j hps
        have hpg : p ∈ Ioo (-(r j.val)) (r j.val) ×ˢ U j.val :=
          ⟨⟨(neg_le_neg (hR j)).trans_lt hp.1.1, hp.1.2.trans_le (hR j)⟩, hpU⟩
        have hgj := (hg j.val).contMDiffAt ((isOpen_Ioo.prod (hU j.val)).mem_nhds hpg)
        exact ((((ρ j).contMDiff).comp contMDiff_snd).contMDiffAt.mul hgj).contMDiffWithinAt
      · have hz : ContMDiffAt P 𝓘(ℝ) ∞ (fun q : ℝ × B ↦ ρ j q.2 * g j.val q) p := by
          refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [continuous_snd.continuousAt.eventually
            (notMem_tsupport_iff_eventuallyEq.mp hps)] with q hq
          simp only [hq, Pi.zero_apply, zero_mul]
        exact hz.contMDiffWithinAt
    have hsum (t : Finset s) :
        ContMDiffOn P 𝓘(ℝ) ∞ (fun p : ℝ × B ↦ ∑ j ∈ t, ρ j p.2 * g j.val p)
          (Ioo (-R) R ×ˢ univ) := by
      induction t using Finset.induction_on with
      | empty => simpa using (contMDiffOn_const (c := (0 : ℝ)))
      | insert j t hj ih =>
        simp only [Finset.sum_insert hj]
        exact (hterm j).add ih
    exact hsum Finset.univ
  · intro p hp
    change (∑ j : s, ρ j p.2 * g j.val p) = u p
    calc
      _ = ∑ j : s, ρ j p.2 * u p := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hps : p.2 ∈ tsupport (ρ j)
        · rw [heq j.val ⟨⟨hp.1.1, hp.1.2.trans_le (hR j)⟩, hρ j hps⟩]
        · rw [image_eq_zero_of_notMem_tsupport hps, zero_mul, zero_mul]
      _ = u p := by
        rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ _), one_mul]

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.exists_smoothExtension_slab
