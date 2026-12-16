import GNPrivateLoopsCurve

noncomputable section

open Set Function Metric Topology Module
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.PeriodTopology

section Spike

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem exists_path_of_rests' {a b : X}
    (f : ℝ → X) (hf : Continuous f) (ha : ∀ t ≤ 0, f t = a) (hb : ∀ t, 1 ≤ t → f t = b) :
    ∃ p : Path a b, ⇑p.extend = f := by
  let p : Path a b :=
    { toFun := fun t => f t.val
      continuous_toFun := hf.comp continuous_subtype_val
      source' := ha 0 le_rfl
      target' := hb 1 le_rfl }
  refine ⟨p, funext fun t => ?_⟩
  rcases le_or_gt t 0 with h | h
  · exact (p.extend_of_le_zero h).trans (ha t h).symm
  rcases le_or_gt 1 t with ht | ht
  · exact (p.extend_of_one_le ht).trans (hb t ht).symm
  · exact p.extend_apply ⟨h.le, ht.le⟩

/-- Pairwise independent vectors of the form `w₀ + a • u`. -/
theorem notMem_span_of_affine_line {w₀ u : E} (hw₀ : w₀ ≠ 0)
    (hu : u ∉ Submodule.span ℝ {w₀}) {a b : ℝ} (hab : a ≠ b) (l : ℝ) :
    w₀ + a • u ≠ l • (w₀ + b • u) := by
  intro h
  have h' : (1 - l) • w₀ = (l * b - a) • u := by
    rw [smul_add, smul_smul] at h
    rw [sub_smul, sub_smul, one_smul, sub_eq_sub_iff_add_eq_add, h, add_comm]
  by_cases hc : l * b - a = 0
  · rw [hc, zero_smul, smul_eq_zero] at h'
    rcases h' with h1 | h1
    · have hl : l = 1 := by linarith
      subst hl
      apply hab
      linarith
    · exact hw₀ h1
  · apply hu
    have : u = ((l * b - a)⁻¹ * (1 - l)) • w₀ := by
      rw [mul_smul, h', smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w₀)

/-- Finitely many smooth spikes from `x₀`, inside a prescribed neighborhood,
each injective and each having its parameter-`1/2` point outside a given
nowhere dense set and outside every other spike. -/
theorem exists_private_spikes (hE : 1 < finrank ℝ E) {ι : Type*} [Finite ι]
    (x₀ : X) {N : Set X} (hN : N ∈ 𝓝 x₀) {B : Set X} (hB : IsNowhereDense B) :
    ∃ (y : ι → X) (σ : ∀ i, Path x₀ (y i)),
      (∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ (σ i).extend) ∧ (∀ i, range (σ i) ⊆ N) ∧
      (∀ i, InjOn (σ i).extend (Icc 0 1)) ∧ (∀ i, (σ i).extend (1 / 2) ∉ B) ∧
      ∀ i j, j ≠ i → (σ i).extend (1 / 2) ∉ range (σ j) := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega : 0 < finrank ℝ E)
  let e := chartAt E x₀
  have hx : x₀ ∈ e.source := mem_chart_source E x₀
  let c := e x₀
  let O := e.target ∩ e.symm ⁻¹' interior N
  have hO : IsOpen O := e.continuousOn_symm.isOpen_inter_preimage e.open_target isOpen_interior
  have hcO : c ∈ O := ⟨e.map_source hx, by
    simp only [mem_preimage, c, e.left_inv hx]; exact mem_interior_iff_mem_nhds.mpr hN⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO c hcO
  -- small nonzero vectors
  let W' := ball (0 : E) (r / 2) ∩ {0}ᶜ
  have hW'o : IsOpen W' := isOpen_ball.inter isOpen_compl_singleton
  have hball2 (w : E) (hw : ‖w‖ < r / 2) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 2) :
      c + h • w ∈ ball c r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0]
    nlinarith [norm_nonneg w]
  have hW'sub : (fun w => c + w) '' W' ⊆ e.target := by
    rintro _ ⟨w, hw, rfl⟩
    have hw' : ‖w‖ < r / 2 := by simpa using hw.1
    have := hball2 w hw' 1 zero_le_one one_le_two
    rw [one_smul] at this
    exact (hball this).1
  have hW'ne : W'.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine ⟨(r / 4 / ‖v‖) • v, ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hnv.ne']
      linarith
    · simp only [mem_compl_iff, mem_singleton_iff, smul_eq_zero, hv, or_false]
      positivity
  have himg : IsOpen (e.symm '' ((fun w => c + w) '' W')) :=
    e.isOpen_image_symm_of_subset_target ((Homeomorph.addLeft c).isOpenMap _ hW'o) hW'sub
  have hnot : ¬ e.symm '' ((fun w => c + w) '' W') ⊆ closure B := by
    intro hsub
    obtain ⟨w, hw⟩ := hW'ne
    have := interior_maximal hsub himg
    rw [hB] at this
    exact this ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  obtain ⟨_, ⟨_, ⟨w₀, hw₀W, rfl⟩, rfl⟩, hw₀B⟩ := not_subset.mp hnot
  let G := W' ∩ (fun w => c + w) ⁻¹' (e.target ∩ e.symm ⁻¹' (closure B)ᶜ)
  have hGo : IsOpen G := hW'o.inter ((e.continuousOn_symm.isOpen_inter_preimage e.open_target
    isClosed_closure.isOpen_compl).preimage (continuous_const.add continuous_id))
  have hw₀G : w₀ ∈ G := ⟨hw₀W, hW'sub ⟨w₀, hw₀W, rfl⟩, hw₀B⟩
  obtain ⟨δ, hδ, hδG⟩ := Metric.isOpen_iff.mp hGo w₀ hw₀G
  have hw₀ : w₀ ≠ 0 := hw₀W.2
  -- a direction off the line of `w₀`
  obtain ⟨v, hv⟩ : ∃ v : E, v ∉ Submodule.span ℝ {w₀} := by
    by_contra h
    simp only [not_exists, not_not] at h
    have htop : Submodule.span ℝ {w₀} = ⊤ := Submodule.eq_top_iff'.mpr h
    have h1 := finrank_span_singleton (K := ℝ) hw₀
    rw [htop, finrank_top] at h1
    omega
  have hv0 : v ≠ 0 := fun h => hv (h ▸ Submodule.zero_mem _)
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  obtain ⟨n, ⟨κ⟩⟩ := Finite.exists_equiv_fin ι
  let ε := δ / (2 * ((n : ℝ) + 1) * ‖v‖)
  have hε : 0 < ε := by positivity
  let u := ε • v
  have hu : u ∉ Submodule.span ℝ {w₀} := by
    intro h
    apply hv
    have : v = ε⁻¹ • u := by rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ h
  let w (i : ι) : E := w₀ + ((κ i : ℕ) : ℝ) • u
  have hwG (i : ι) : w i ∈ G := by
    apply hδG
    rw [mem_ball, dist_eq_norm]
    simp only [w, add_sub_cancel_left, u, smul_smul, norm_smul, Real.norm_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) hε.le)]
    have hk : ((κ i : ℕ) : ℝ) ≤ n := by exact_mod_cast (κ i).isLt.le
    calc ((κ i : ℕ) : ℝ) * ε * ‖v‖ ≤ n * ε * ‖v‖ := by gcongr
      _ = n * δ / (2 * ((n : ℝ) + 1)) := by
        simp only [ε]; field_simp
      _ < δ := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
  have hwnorm (i : ι) : ‖w i‖ < r / 2 := by simpa using (hwG i).1.1
  have hwne (i : ι) : w i ≠ 0 := (hwG i).1.2
  have hindep (i j : ι) (hij : j ≠ i) (l : ℝ) : w i ≠ l • w j :=
    notMem_span_of_affine_line hw₀ hu
      (fun h => hij (κ.injective (Fin.ext (by exact_mod_cast h.symm)))) l
  -- the spikes
  let cc (i : ι) (t : ℝ) : E := c + (2 * Real.smoothTransition t) • w i
  have hcc (i : ι) (t : ℝ) : cc i t ∈ ball c r :=
    hball2 _ (hwnorm i) _ (by positivity [Real.smoothTransition.nonneg t])
      (by linarith [Real.smoothTransition.le_one t])
  let f (i : ι) : ℝ → X := e.symm ∘ cc i
  have hf (i : ι) : ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ (f i) := by
    have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ (cc i) :=
      (contDiff_const.add ((contDiff_const.mul Real.smoothTransition.contDiff).smul
        contDiff_const)).contMDiff
    exact (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ,E)) x₀).comp_contMDiff hc (fun t => by
      rw [extChartAt_target]
      exact ⟨(hball (hcc i t)).1, ⟨cc i t, rfl⟩⟩)
  have hf₀ (i : ι) (t : ℝ) (ht : t ≤ 0) : f i t = x₀ := by
    simp [f, cc, Real.smoothTransition.zero_of_nonpos ht, c, e.left_inv hx]
  have hf₁ (i : ι) (t : ℝ) (ht : 1 ≤ t) : f i t = e.symm (c + (2 : ℝ) • w i) := by
    simp [f, cc, Real.smoothTransition.one_of_one_le ht]
  choose σ hσ using fun i => exists_path_of_rests' (f i) (hf i).continuous (hf₀ i) (hf₁ i)
  have hhalf (i : ι) : (σ i).extend (1 / 2) = e.symm (c + w i) := by
    rw [hσ i]
    show e.symm (c + (2 * Real.smoothTransition (1 / 2)) • w i) = _
    rw [smoothTransition_half]
    norm_num
  have hrange (i : ι) {p : X} (hp : p ∈ range (σ i)) :
      ∃ t, p = e.symm (cc i t) := by
    obtain ⟨t, rfl⟩ := hp
    exact ⟨t, by rw [← Path.extend_extends', hσ i]; rfl⟩
  have hinjT : InjOn e.symm e.target := by
    simpa using e.symm.injOn
  refine ⟨fun i => e.symm (c + (2 : ℝ) • w i), σ, fun i => by rw [hσ i]; exact hf i,
    fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · intro p hp
    obtain ⟨t, rfl⟩ := hrange i hp
    exact interior_subset (hball (hcc i t)).2
  · intro s hs s' hs' hss
    rw [hσ i] at hss
    have h1 := hinjT (hball (hcc i s)).1 (hball (hcc i s')).1 hss
    simp only [cc, add_right_inj] at h1
    have h2 := smul_left_injective ℝ (hwne i) h1
    have h3 : Real.smoothTransition s = Real.smoothTransition s' := by
      simpa using h2
    exact smoothTransition_strictMonoOn.injOn hs hs' h3
  · rw [hhalf i]
    exact fun h => (hwG i).2.2 (subset_closure h)
  · rw [hhalf i]
    intro hp
    obtain ⟨t, ht⟩ := hrange j hp
    have hci : c + w i ∈ e.target := by
      have := hball2 _ (hwnorm i) 1 zero_le_one one_le_two
      rw [one_smul] at this
      exact (hball this).1
    have h1 := hinjT hci (hball (hcc j t)).1 ht
    simp only [cc, add_right_inj] at h1
    exact hindep i j hij _ h1

end Spike

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.exists_private_spikes
