import CompactChartDisk
import Mathlib.Topology.Homotopy.Equiv

noncomputable section

open Set Function Topology Metric Filter unitInterval
open scoped Topology

namespace PLaplaceGenus.PeriodTopology

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

namespace ChartDisk

variable {X : Type*} [TopologicalSpace X] {p : X} {V : Set X}
variable (D : ChartDisk p V)

set_option quotPrecheck false in
local notation "P" => ({p}ᶜ : Set X)

def radial (t : ℝ) (y : E₂) : E₂ :=
  D.c p + ((max (dist y (D.c p)) (t * D.radius)) / dist y (D.c p)) • (y - D.c p)

theorem radial_continuousAt (t : ℝ) {y : E₂} (hy : y ≠ D.c p) :
    ContinuousAt (fun q : ℝ × E₂ ↦ D.radial q.1 q.2) (t, y) := by
  have hd : Continuous (fun q : ℝ × E₂ ↦ dist q.2 (D.c p)) :=
    continuous_snd.dist continuous_const
  exact continuousAt_const.add
    (((hd.max (continuous_fst.mul continuous_const)).continuousAt.div hd.continuousAt
      (dist_ne_zero.mpr hy)).smul (continuous_snd.sub continuous_const).continuousAt)

theorem radial_fixed {t : ℝ} {y : E₂} (hy : y ≠ D.c p) (ht : t * D.radius ≤ dist y (D.c p)) :
    D.radial t y = y := by
  rw [radial, max_eq_left ht, div_self (dist_ne_zero.mpr hy), one_smul]
  abel

theorem radial_dist {t : ℝ} {y : E₂} (hy : y ≠ D.c p) :
    dist (D.radial t y) (D.c p) = max (dist y (D.c p)) (t * D.radius) := by
  have hd : 0 < dist y (D.c p) := dist_pos.mpr hy
  have hm : 0 ≤ max (dist y (D.c p)) (t * D.radius) := hd.le.trans (le_max_left _ _)
  rw [radial, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hm hd.le), ← dist_eq_norm, div_mul_cancel₀ _ hd.ne']

theorem radial_maps_target (t : I) {y : E₂} (hy : y ≠ D.c p) (hcy : y ∈ D.c.target) :
    D.radial t.val y ∈ D.c.target := by
  by_cases hd : D.radius ≤ dist y (D.c p)
  · rwa [D.radial_fixed hy ((mul_le_of_le_one_left D.radius_pos.le t.property.2).trans hd)]
  · apply D.closedBall_target
    rw [mem_closedBall, D.radial_dist hy, max_le_iff]
    exact ⟨(lt_of_not_ge hd).le, mul_le_of_le_one_left D.radius_pos.le t.property.2⟩

open Classical in
def retractValue (t : I) (x : P) : X :=
  if x.val ∈ D.c.source then D.c.symm (D.radial t.val (D.c x.val)) else x.val

theorem chart_ne_center (x : P) (hx : x.val ∈ D.c.source) : D.c x.val ≠ D.c p :=
  fun h ↦ x.property (D.c.injOn hx D.center_mem h)

theorem retractValue_fixed {t : I} {x : P} (hx : x.val ∈ D.core) :
    D.retractValue t x = x.val := by
  by_cases hcx : x.val ∈ D.c.source
  · have hd : D.radius ≤ dist (D.c x.val) (D.c p) := by
      apply le_of_not_gt
      intro h
      exact hx ((D.mem_disk_iff hcx).mpr h)
    simp only [retractValue, ite_eq_left hcx]
    rw [D.radial_fixed (D.chart_ne_center x hcx)
      ((mul_le_of_le_one_left D.radius_pos.le t.property.2).trans hd), D.c.left_inv hcx]
  · simp only [retractValue, ite_eq_right hcx]

theorem continuous_retractValue [T2Space X] : Continuous (fun q : I × P ↦ D.retractValue q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  intro q
  let Xread : I × P → X := fun u ↦ u.2.val
  have hXread : Continuous Xread := continuous_subtype_val.comp continuous_snd
  by_cases hq : q.2.val ∈ D.c.source
  · have hloc : q.2.val ∈ D.c.source := hq
    have hc0 : ContinuousAt D.c (Xread q) :=
      D.c.continuousOn.continuousAt (D.c.open_source.mem_nhds hloc)
    have hc : ContinuousAt (fun u : I × P ↦ D.c u.2.val) q :=
      hc0.comp' hXread.continuousAt
    let F (u : I × P) : ℝ × E₂ := (u.1.val, D.c u.2.val)
    have hF : ContinuousAt F q :=
      ((continuous_subtype_val.comp continuous_fst).continuousAt.prodMk hc)
    have hR : ContinuousAt (fun s : ℝ × E₂ ↦ D.radial s.1 s.2) (F q) :=
      D.radial_continuousAt q.1.val (D.chart_ne_center q.2 hq)
    let R (u : I × P) : E₂ := D.radial u.1.val (D.c u.2.val)
    have hd : ContinuousAt R q := hR.comp' hF
    have ht := D.radial_maps_target q.1 (D.chart_ne_center q.2 hq) (D.c.map_source hq)
    have hsymm0 : ContinuousAt D.c.symm (R q) :=
      D.c.symm.continuousOn.continuousAt (D.c.open_target.mem_nhds ht)
    have hsymm : ContinuousAt (fun u : I × P ↦ D.c.symm (D.radial u.1.val (D.c u.2.val))) q :=
      hsymm0.comp' hd
    refine hsymm.congr_of_eventuallyEq ?_
    filter_upwards [hXread.continuousAt.eventually (D.c.open_source.mem_nhds hq)] with u hu
    exact ite_eq_left hu
  · have hclosed : q.2.val ∉ D.closedDisk := fun h ↦ hq (D.closedDisk_subset_source h)
    refine hXread.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hXread.continuousAt.eventually (D.isClosed_closedDisk.isOpen_compl.mem_nhds hclosed)]
      with u hu
    exact D.retractValue_fixed (fun h ↦ hu (D.disk_subset_closedDisk h))

theorem retractValue_punctured (t : I) (x : P) : D.retractValue t x ∈ P := by
  by_cases hx : x.val ∈ D.c.source
  · let y := D.radial t.val (D.c x.val)
    have ht : y ∈ D.c.target :=
      D.radial_maps_target t (D.chart_ne_center x hx) (D.c.map_source hx)
    intro heq
    have h := congrArg D.c (mem_singleton_iff.mp heq)
    rw [show D.retractValue t x = D.c.symm y from ite_eq_left hx, D.c.right_inv ht] at h
    have hp : 0 < dist y (D.c p) := by
      rw [show y = _ from rfl, D.radial_dist (D.chart_ne_center x hx)]
      exact (dist_pos.mpr (D.chart_ne_center x hx)).trans_le (le_max_left _ _)
    rw [h, dist_self] at hp
    exact (lt_irrefl 0 hp)
  · simpa only [retractValue, ite_eq_right hx] using x.property

theorem retractValue_zero (x : P) : D.retractValue 0 x = x.val := by
  by_cases hx : x.val ∈ D.c.source
  · rw [retractValue, ite_eq_left hx, D.radial_fixed (D.chart_ne_center x hx), D.c.left_inv hx]
    change (0 : ℝ) * D.radius ≤ _
    rw [zero_mul]
    exact dist_nonneg
  · rw [retractValue, ite_eq_right hx]

theorem retractValue_one (x : P) : D.retractValue 1 x ∈ D.core := by
  by_cases hx : x.val ∈ D.c.source
  · let y := D.radial (1 : ℝ) (D.c x.val)
    have ht : y ∈ D.c.target :=
      D.radial_maps_target 1 (D.chart_ne_center x hx) (D.c.map_source hx)
    have hm : D.radius ≤ dist y (D.c p) := by
      rw [show y = _ from rfl, D.radial_dist (D.chart_ne_center x hx), one_mul]
      exact le_max_right _ _
    rw [retractValue, ite_eq_left hx]
    intro hd
    have hc := (D.mem_disk_iff (D.c.map_target ht)).mp hd
    rw [D.c.right_inv ht, mem_ball] at hc
    exact not_lt_of_ge hm hc
  · rw [retractValue, ite_eq_right hx]
    exact fun h ↦ hx (D.disk_subset_source h)

/-- Inclusion of the compact disk-complement core into the punctured
surface. -/
def includeCore : C(D.core, P) :=
  ⟨fun x ↦ ⟨x.val, D.core_subset_punctured x.property⟩, continuous_subtype_val.subtype_mk _⟩

/-- Endpoint of the radial expansion homotopy, with values in the core. -/
def retractCore [T2Space X] : C(P, D.core) :=
  ⟨fun x ↦ ⟨D.retractValue 1 x, D.retractValue_one x⟩,
    (D.continuous_retractValue.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem retractCore_includeCore [T2Space X] : D.retractCore.comp D.includeCore = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact D.retractValue_fixed x.property

/-- The punctured surface strongly deformation retracts onto the actual
compact core. The Mathlib homotopy fixes the image of the inclusion. -/
def coreHomotopy [T2Space X] :
    (ContinuousMap.id P).HomotopyRel (D.includeCore.comp D.retractCore) (range D.includeCore) where
  toHomotopy :=
    { toFun := fun q ↦ ⟨D.retractValue q.1 q.2, D.retractValue_punctured q.1 q.2⟩
      continuous_toFun := D.continuous_retractValue.subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext (D.retractValue_zero x)
      map_one_left := fun _ ↦ rfl }
  prop' := by
    rintro t _ ⟨x, rfl⟩
    exact Subtype.ext (D.retractValue_fixed x.property)

end ChartDisk

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.ChartDisk.coreHomotopy
