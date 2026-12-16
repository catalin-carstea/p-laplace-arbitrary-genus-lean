import FiniteLoopGeneration
import ChartDiskFundamentalGroupoid
import PuncturedDoubleRegularCore
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Analysis.Convex.Contractible

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold Topology ContinuousMap

namespace PLaplaceGenus.PeriodTopology

section MetricCover

universe u

variable {X : Type u} [MetricSpace X]

/-- On a compact subset, sufficiently small path-connected chart neighborhoods
have the property that every intersecting pair lies in a simply connected chart. -/
theorem exists_finite_small_cover (S : Set X) (hS : IsCompact S)
    (hlocal : ∀ x ∈ S, ∀ W ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ IsSimplyConnected V) :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → Set X),
      (∀ i, IsOpen (U i)) ∧ (∀ i, IsPathConnected (U i)) ∧
      (∀ i j, (U i ∩ U j).Nonempty →
        ∃ V : Set X, IsSimplyConnected V ∧ U i ∪ U j ⊆ V) ∧ S ⊆ ⋃ i, U i := by
  classical
  choose V hVo hcV _ hVsc using fun c : S => hlocal c c.property univ Filter.univ_mem
  choose r hr hball using fun c : S => Metric.isOpen_iff.mp (hVo c) c (hcV c)
  let coarse (c : S) : Set X := ball c.val (r c / 3)
  have hcoarse : S ⊆ ⋃ c, coarse c := by
    intro z hz
    exact mem_iUnion_of_mem ⟨z,hz⟩ (mem_ball_self (div_pos (hr ⟨z,hz⟩) (by norm_num)))
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover coarse (fun _ => isOpen_ball) hcoarse
  have small_radius (A : Finset S) : ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ A, ε ≤ r c / 3 := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert c A _ ih =>
        obtain ⟨ε, hε, hA⟩ := ih
        refine ⟨min ε (r c / 3), lt_min hε (div_pos (hr c) (by norm_num)), ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact min_le_right ..
        · exact (min_le_left ..).trans (hA _ hz)
  obtain ⟨ε, hε, hεT⟩ := small_radius T
  have hcompare (z : S) : ∃ A : Set X, IsSimplyConnected A ∧ ball z.val ε ⊆ A := by
    have hz := hT z.property
    obtain ⟨c, hc⟩ := mem_iUnion.mp hz
    obtain ⟨hcT, hzc⟩ := mem_iUnion.mp hc
    refine ⟨V c, hVsc c, ?_⟩
    intro y hy
    apply hball c
    rw [mem_ball] at hy ⊢
    have hzcl : dist z.val c.val < r c / 3 := hzc
    exact (dist_triangle y z.val c.val).trans_lt (by linarith [hεT c hcT, hr c])
  choose U hUo hcU hUball hUsc using fun c : S => hlocal c c.property
    (ball c.val (ε / 3)) (ball_mem_nhds _ (div_pos hε (by norm_num)))
  have hcover : S ⊆ ⋃ c, U c := fun z hz => mem_iUnion_of_mem ⟨z,hz⟩ (hcU ⟨z,hz⟩)
  obtain ⟨J, hJ⟩ := hS.elim_finite_subcover U hUo hcover
  refine ⟨↥J, inferInstance, fun i => U i.val, fun i => hUo i.val,
    fun i => (hUsc i.val).isPathConnected, ?_, ?_⟩
  · intro i j hij
    obtain ⟨w, hi, hj⟩ := hij
    obtain ⟨A, hAsc, hA⟩ := hcompare i.val
    refine ⟨A, hAsc, ?_⟩
    rintro z (hz | hz)
    · exact hA ((ball_subset_ball (by linarith)) (hUball i.val hz))
    · apply hA
      have hw₁ : dist w i.val.val < ε / 3 := hUball i.val hi
      have hw₂ : dist w j.val.val < ε / 3 := hUball j.val hj
      have hz₂ : dist z j.val.val < ε / 3 := hUball j.val hz
      rw [mem_ball]
      calc
        dist z i.val.val ≤ dist z j.val.val + dist j.val.val i.val.val :=
          dist_triangle ..
        _ ≤ dist z j.val.val + (dist j.val.val w + dist w i.val.val) :=
          add_le_add_right (dist_triangle ..) _
        _ < ε := by rw [dist_comm j.val.val w]; linarith
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hJ hz)
    obtain ⟨hiJ, hiU⟩ := mem_iUnion.mp hi
    exact mem_iUnion_of_mem ⟨i,hiJ⟩ hiU

end MetricCover

section Charts

variable {X : Type*} [TopologicalSpace X]

/-- Pull back a small convex ball in a boundaryless chart to an open simply
connected neighborhood inside an arbitrary given neighborhood. -/
theorem exists_isOpen_isSimplyConnected_subset_nhds (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X] (x : X) {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ IsSimplyConnected V := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  obtain ⟨O, hOW, hOo, hxO⟩ := mem_nhds_iff.mp hW
  have hO : IsOpen (e.source ∩ O) := e.open_source.inter hOo
  have hE : IsOpen (e '' (e.source ∩ O)) := e.isOpen_image_of_subset_source hO inter_subset_left
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hE (e x) ⟨x, ⟨hx,hxO⟩, rfl⟩
  have htarget : ball (e x) r ⊆ e.target := hball.trans (fun _ ⟨z, hz, h⟩ => h ▸ e.map_source hz.1)
  refine ⟨e.symm '' ball (e x) r, e.isOpen_image_symm_of_subset_target isOpen_ball htarget,
    ⟨e x, mem_ball_self hr, e.left_inv hx⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hball hy
    exact (e.left_inv hz.1).symm ▸ hOW hz.2
  · let : ContractibleSpace (ball (e x) r) :=
      (convex_ball _ r).contractibleSpace ⟨_, mem_ball_self hr⟩
    exact (e.symm.homeomorphOfImageSubsetSource htarget rfl).symm.toHomotopyEquiv.simplyConnectedSpace

end Charts

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.exists_finite_small_cover
