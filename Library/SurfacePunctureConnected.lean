import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

noncomputable section

open Set Function Topology Metric

namespace PLaplaceGenus.SurfaceDouble

/-- A point with a connected punctured neighborhood cannot disconnect a
preconnected T1 space. -/
theorem isPreconnected_puncture_of_local {X : Type*} [TopologicalSpace X] [T1Space X]
    [PreconnectedSpace X] (p : X) {W : Set X} (hW : IsOpen W) (hp : p ∈ W)
    (hlocal : IsPreconnected (W \ {p})) : IsPreconnected ({p}ᶜ : Set X) := by
  let S := ({p}ᶜ : Set X)
  have hS : IsOpen S := isOpen_compl_singleton
  intro u v hu hv huv hsu hsv
  have hcase (a b : Set X) (ha : IsOpen a) (hb : IsOpen b)
      (hab : S ⊆ a ∪ b) (hsa : (S ∩ a).Nonempty) (hsb : (S ∩ b).Nonempty)
      (hWa : W \ {p} ⊆ a) : (S ∩ (a ∩ b)).Nonempty := by
    have hcov : (univ : Set X) ⊆ (a ∪ W) ∪ (b ∩ S) := by
      intro x _
      by_cases hx : x = p
      · exact Or.inl (Or.inr (hx.symm ▸ hp))
      · have hxs : x ∈ S := hx
        rcases hab hxs with hxa | hxb
        · exact Or.inl (Or.inl hxa)
        · exact Or.inr ⟨hxb, hxs⟩
    obtain ⟨x, _, hxaw, hxb, hxs⟩ := isPreconnected_univ _ _ (ha.union hW) (hb.inter hS) hcov
      (by
        obtain ⟨y, _, hya⟩ := hsa
        exact ⟨y, mem_univ _, Or.inl hya⟩)
      (by
        obtain ⟨y, hys, hyb⟩ := hsb
        exact ⟨y, mem_univ _, hyb, hys⟩)
    rcases hxaw with hxa | hxw
    · exact ⟨x, hxs, hxa, hxb⟩
    · exact ⟨x, hxs, hWa ⟨hxw, hxs⟩, hxb⟩
  by_cases hWu : W \ {p} ⊆ u
  · exact hcase u v hu hv huv hsu hsv hWu
  by_cases hWv : W \ {p} ⊆ v
  · have h := hcase v u hv hu (by rwa [union_comm]) hsv hsu hWv
    rwa [inter_comm v u] at h
  obtain ⟨a, ha, hau⟩ := not_subset.mp hWu
  obtain ⟨b, hb, hbv⟩ := not_subset.mp hWv
  have hav : a ∈ v := (huv ha.2).resolve_left hau
  have hbu : b ∈ u := (huv hb.2).resolve_right hbv
  obtain ⟨x, hx, hxu, hxv⟩ := hlocal u v hu hv (fun _ hz ↦ huv hz.2)
    ⟨b, hb, hbu⟩ ⟨a, ha, hav⟩
  exact ⟨x, hx.2, hxu, hxv⟩

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

theorem exists_connected_puncturedChart {X : Type*} [TopologicalSpace X] [ChartedSpace E₂ X]
    (p : X) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ IsConnected (W \ {p}) := by
  let c := chartAt E₂ p
  have hcp : p ∈ c.source := mem_chart_source E₂ p
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hcp))
  let U := OpenPartialHomeomorph.univBall (c p) r
  let e := U.trans c.symm
  have hmaps : MapsTo U univ c.target := by
    intro x _
    apply hball
    rw [← OpenPartialHomeomorph.univBall_target (c p) hr]
    exact U.map_source (by simp [U])
  have hsource : e.source = univ := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source, univ_inter]
    exact eq_univ_of_forall fun x ↦ hmaps (mem_univ x)
  have hcenter : e 0 = p := by
    change c.symm (U 0) = p
    rw [show U 0 = c p from OpenPartialHomeomorph.univBall_apply_zero _ _]
    exact c.left_inv hcp
  have hp : p ∈ e.target := hcenter ▸ e.map_source (by rw [hsource]; exact mem_univ _)
  have hec : Continuous e := continuousOn_univ.mp (hsource ▸ e.continuousOn)
  have hset : e '' ({0}ᶜ : Set E₂) = e.target \ {p} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨e.map_source (by rw [hsource]; exact mem_univ _), ?_⟩
      intro hep
      apply hy
      apply e.injOn (by rw [hsource]; exact mem_univ _) (by rw [hsource]; exact mem_univ _)
      exact (mem_singleton_iff.mp hep).trans hcenter.symm
    · rintro ⟨hxe, hxp⟩
      refine ⟨e.symm x, ?_, e.right_inv hxe⟩
      intro hzero
      apply hxp
      calc
        x = e (e.symm x) := (e.right_inv hxe).symm
        _ = e 0 := congrArg e (mem_singleton_iff.mp hzero)
        _ = p := hcenter
  have hdim : 1 < Module.rank ℝ E₂ := by
    rw [← Module.finrank_eq_rank]
    norm_num
  have hconn := isConnected_compl_singleton_of_one_lt_rank hdim (0 : E₂)
  exact ⟨e.target, e.open_target, hp, hset ▸ hconn.image e hec.continuousOn⟩

/-- Removing any point from a connected Hausdorff surface leaves a
connected open subspace. -/
theorem isConnected_puncture {X : Type*} [TopologicalSpace X] [T1Space X]
    [ChartedSpace E₂ X] [ConnectedSpace X] (p : X) : IsConnected ({p}ᶜ : Set X) := by
  obtain ⟨W, hW, hp, hlocal⟩ := exists_connected_puncturedChart p
  obtain ⟨x, hx⟩ := hlocal.nonempty
  refine ⟨⟨x, hx.2⟩, ?_⟩
  exact isPreconnected_puncture_of_local p hW hp hlocal.isPreconnected

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.isConnected_puncture
