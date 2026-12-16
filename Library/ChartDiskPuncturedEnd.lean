import CompactChartDisk
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

noncomputable section

open Set Function Topology Metric Filter
open scoped Topology

namespace PLaplaceGenus.PeriodTopology.ChartDisk

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [TopologicalSpace X] {p : X} {V : Set X} (D : ChartDisk p V)

/-- The end left by removing the compact core from the punctured surface. -/
def puncturedEnd : Set ↑({p}ᶜ : Set X) := Subtype.val ⁻¹' D.disk

theorem exists_puncturedDisk_image :
    ∃ g : E₂ → X, Continuous g ∧ g 0 = p ∧
      g '' ({0}ᶜ : Set E₂) = D.disk \ {p} := by
  let U : OpenPartialHomeomorph E₂ E₂ :=
    OpenPartialHomeomorph.univBall (D.c p) D.radius
  let g : E₂ → X := D.c.symm ∘ U
  have hs : U.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : U.target = ball (D.c p) D.radius := OpenPartialHomeomorph.univBall_target _ D.radius_pos
  have hzero : U 0 = D.c p := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hmaps (v : E₂) : U v ∈ ball (D.c p) D.radius := by
    rw [← ht]
    exact U.map_source (by rw [hs]; exact mem_univ _)
  have hmaps' (v : E₂) : U v ∈ D.c.target := D.closedBall_target (ball_subset_closedBall (hmaps v))
  have hg : Continuous g := D.c.symm.continuousOn.comp_continuous
    (OpenPartialHomeomorph.continuous_univBall _ _) hmaps'
  have hg0 : g 0 = p := by
    change D.c.symm (U 0) = _
    rw [hzero, D.c.left_inv D.center_mem]
  refine ⟨g, hg, hg0, ?_⟩
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨⟨U v, hmaps v, rfl⟩, ?_⟩
    intro h
    have hUv := congrArg D.c (mem_singleton_iff.mp h)
    change D.c (D.c.symm (U v)) = D.c p at hUv
    rw [D.c.right_inv (hmaps' v), ← hzero] at hUv
    apply hv
    exact U.injOn (by rw [hs]; exact mem_univ _) (by rw [hs]; exact mem_univ _) hUv
  · rintro ⟨⟨y, hy, rfl⟩, hne⟩
    have hyT : y ∈ U.target := ht.symm ▸ hy
    have hUy := U.right_inv hyT
    refine ⟨U.symm y, ?_, ?_⟩
    · intro hu
      apply hne
      change D.c.symm y = p
      rw [← hUy, mem_singleton_iff.mp hu, hzero, D.c.left_inv D.center_mem]
    · change D.c.symm (U (U.symm y)) = D.c.symm y
      rw [hUy]

theorem center_mem_closure_puncturedDisk :
    p ∈ closure (D.disk \ {p}) := by
  obtain ⟨g, hg, h0, he⟩ := D.exists_puncturedDisk_image
  have hD : Dense ({0}ᶜ : Set E₂) := (countable_singleton (0 : E₂)).dense_compl ℝ
  have h := mem_closure_image hg.continuousAt (hD 0)
  rw [he, h0] at h
  exact h

theorem isConnected_puncturedEnd : IsConnected D.puncturedEnd := by
  obtain ⟨g, hg, _, he⟩ := D.exists_puncturedDisk_image
  have hdim : 1 < Module.rank ℝ E₂ := by rw [← Module.finrank_eq_rank]; norm_num
  let : ConnectedSpace ↑({0}ᶜ : Set E₂) :=
    isConnected_iff_connectedSpace.mp (isConnected_compl_singleton_of_one_lt_rank hdim 0)
  let G (x : ↑({0}ᶜ : Set E₂)) : ↑({p}ᶜ : Set X) :=
    ⟨g x, (show g x ∈ D.disk \ {p} by rw [← he]; exact ⟨x, x.property, rfl⟩).2⟩
  have hG : Continuous G := (hg.comp continuous_subtype_val).subtype_mk _
  have hR : range G = D.puncturedEnd := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact (show g x ∈ D.disk \ {p} by rw [← he]; exact ⟨x, x.property, rfl⟩).1
    · intro hz
      have hz' : z.val ∈ g '' ({0}ᶜ : Set E₂) := by rw [he]; exact ⟨hz, z.property⟩
      obtain ⟨x, hx, heq⟩ := hz'
      exact ⟨⟨x, hx⟩, Subtype.ext heq⟩
  rw [← hR]
  exact isConnected_range hG

theorem not_isCompact_closure_puncturedEnd [T2Space X] :
    ¬IsCompact (closure D.puncturedEnd) := by
  intro h
  have hclosed : IsClosed (Subtype.val '' closure D.puncturedEnd) :=
    (h.image continuous_subtype_val).isClosed
  have hm : D.disk \ {p} ⊆ Subtype.val '' closure D.puncturedEnd := by
    intro x hx
    exact ⟨⟨x,hx.2⟩, subset_closure hx.1, rfl⟩
  have hp := closure_minimal hm hclosed D.center_mem_closure_puncturedDisk
  obtain ⟨x, _, hx⟩ := hp
  exact x.property (mem_singleton_iff.mpr hx)

end PLaplaceGenus.PeriodTopology.ChartDisk

#print axioms PLaplaceGenus.PeriodTopology.ChartDisk.isConnected_puncturedEnd
#print axioms PLaplaceGenus.PeriodTopology.ChartDisk.not_isCompact_closure_puncturedEnd
