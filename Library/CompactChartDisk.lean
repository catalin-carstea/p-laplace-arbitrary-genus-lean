import SurfaceOrientedPuncturedDouble

noncomputable section

open Set Function Topology Metric TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.PeriodTopology

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [TopologicalSpace X]

/-- A chart disk whose closed coordinate ball lies in a prescribed open
neighborhood of its center. -/
structure ChartDisk (p : X) (V : Set X) where
  c : OpenPartialHomeomorph X E₂
  center_mem : p ∈ c.source
  radius : ℝ
  radius_pos : 0 < radius
  closedBall_target : closedBall (c p) radius ⊆ c.target
  closedBall_image : c.symm '' closedBall (c p) radius ⊆ V

variable {p : X} {V : Set X}

theorem exists_chartDisk [ChartedSpace E₂ X] (hV : IsOpen V) (hp : p ∈ V) : Nonempty (ChartDisk p V) := by
  let c := chartAt E₂ p
  have hcp : p ∈ c.source := mem_chart_source E₂ p
  have hW : IsOpen (c.target ∩ c.symm ⁻¹' V) := c.symm.isOpen_inter_preimage hV
  have hcp' : c p ∈ c.target ∩ c.symm ⁻¹' V := by
    refine ⟨c.map_source hcp, ?_⟩
    change c.symm (c p) ∈ V
    rwa [c.left_inv hcp]
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hcp')
  have hclosed : closedBall (c p) (r / 2) ⊆ c.target ∩ c.symm ⁻¹' V :=
    (closedBall_subset_ball (half_lt_self hr)).trans hsub
  exact ⟨⟨c, hcp, r / 2, half_pos hr, hclosed.trans inter_subset_left,
    image_subset_iff.mpr (hclosed.trans inter_subset_right)⟩⟩

namespace ChartDisk

variable (D : ChartDisk p V)

def disk : Set X := D.c.symm '' ball (D.c p) D.radius
def closedDisk : Set X := D.c.symm '' closedBall (D.c p) D.radius
def core : Set X := D.diskᶜ

theorem disk_subset_closedDisk : D.disk ⊆ D.closedDisk :=
  image_mono ball_subset_closedBall

theorem disk_subset_source : D.disk ⊆ D.c.source := by
  rintro _ ⟨y, hy, rfl⟩
  exact D.c.map_target (D.closedBall_target (ball_subset_closedBall hy))

theorem closedDisk_subset_source : D.closedDisk ⊆ D.c.source := by
  rintro _ ⟨y, hy, rfl⟩
  exact D.c.map_target (D.closedBall_target hy)

theorem isOpen_disk : IsOpen D.disk :=
  D.c.isOpen_image_symm_of_subset_target isOpen_ball
    (ball_subset_closedBall.trans D.closedBall_target)

theorem isCompact_closedDisk : IsCompact D.closedDisk :=
  (isCompact_closedBall _ _).image_of_continuousOn (D.c.symm.continuousOn.mono D.closedBall_target)

theorem isClosed_closedDisk [T2Space X] : IsClosed D.closedDisk :=
  D.isCompact_closedDisk.isClosed

theorem center_mem_disk : p ∈ D.disk :=
  ⟨D.c p, mem_ball_self D.radius_pos, D.c.left_inv D.center_mem⟩

theorem isClosed_core : IsClosed D.core := D.isOpen_disk.isClosed_compl

theorem isCompact_core [CompactSpace X] : IsCompact D.core := D.isClosed_core.isCompact

theorem core_subset_punctured : D.core ⊆ {p}ᶜ := by
  intro x hx hxp
  exact hx (mem_singleton_iff.mp hxp ▸ D.center_mem_disk)

theorem keptOutside (x : X) (hx : x ∉ V) : x ∈ D.core :=
  fun hx' ↦ hx (D.closedBall_image (D.disk_subset_closedDisk hx'))

theorem mem_disk_iff {x : X} (hx : x ∈ D.c.source) :
    x ∈ D.disk ↔ D.c x ∈ ball (D.c p) D.radius := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [D.c.right_inv (D.closedBall_target (ball_subset_closedBall hy))]
  · exact fun hy ↦ ⟨D.c x, hy, D.c.left_inv hx⟩

theorem mem_closedDisk_iff {x : X} (hx : x ∈ D.c.source) :
    x ∈ D.closedDisk ↔ D.c x ∈ closedBall (D.c p) D.radius := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [D.c.right_inv (D.closedBall_target hy)]
  · exact fun hy ↦ ⟨D.c x, hy, D.c.left_inv hx⟩

end ChartDisk

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.exists_chartDisk
#print axioms PLaplaceGenus.PeriodTopology.ChartDisk.isCompact_core
