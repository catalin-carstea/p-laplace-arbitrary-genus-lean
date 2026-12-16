import PuncturedDoubleLoopGenerators
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.PeriodTopology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

private theorem exists_path_of_rests {a b : X}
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

private theorem exists_smooth_path_chartBall (z : X) :
    ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ IsSimplyConnected U ∧
      ∀ a b, a ∈ U → b ∈ U → ∃ p : Path a b, range p ⊆ U ∧
        ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ p.extend := by
  let e := chartAt E z
  have hz : z ∈ e.source := mem_chart_source E z
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e z) (e.map_source hz)
  let U := e.symm '' ball (e z) r
  refine ⟨U, e.isOpen_image_symm_of_subset_target isOpen_ball hball,
    ⟨e z, mem_ball_self hr, e.left_inv hz⟩, ?_, ?_⟩
  · let : ContractibleSpace (ball (e z) r) :=
      (convex_ball _ r).contractibleSpace ⟨_, mem_ball_self hr⟩
    exact (e.symm.homeomorphOfImageSubsetSource hball rfl).symm.toHomotopyEquiv.simplyConnectedSpace
  · rintro a b ⟨a', ha, rfl⟩ ⟨b', hb, rfl⟩
    let c (t : ℝ) := a' + Real.smoothTransition t • (b' - a')
    have hcBall (t : ℝ) : c t ∈ ball (e z) r :=
      (convex_ball _ _).add_smul_sub_mem ha hb
        ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    let f : ℝ → X := e.symm ∘ c
    have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ c :=
      (contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)).contMDiff
    have hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ f :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ,E)) z).comp_contMDiff hc (fun t => by
        rw [extChartAt_target]
        exact ⟨hball (hcBall t), ⟨c t, rfl⟩⟩)
    have hf₀ (t : ℝ) (ht : t ≤ 0) : f t = e.symm a' := by
      simp [f, c, Real.smoothTransition.zero_of_nonpos ht]
    have hf₁ (t : ℝ) (ht : 1 ≤ t) : f t = e.symm b' := by
      simp [f, c, Real.smoothTransition.one_of_one_le ht]
    obtain ⟨p, hp⟩ := exists_path_of_rests f hf.continuous hf₀ hf₁
    refine ⟨p, ?_, by rw [hp]; exact hf⟩
    rintro _ ⟨t, rfl⟩
    exact ⟨c t, hcBall t, (congrFun hp t).symm.trans (p.extend_apply t.property)⟩

private theorem path_homotopic_of_simplyConnected {a b : X} {U : Set X} (hU : IsSimplyConnected U)
    (p q : Path a b) (hp : range p ⊆ U) (hq : range q ⊆ U) : p.Homotopic q := by
  have ha : a ∈ U := hp ⟨0, p.source⟩
  have hb : b ∈ U := hp ⟨1, p.target⟩
  let : SimplyConnectedSpace U := hU
  let p' : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ := p.codRestrict (fun t => hp (mem_range_self t))
  let q' : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ := q.codRestrict (fun t => hq (mem_range_self t))
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p' q'
  have hh : (p'.map continuous_subtype_val).Homotopic (q'.map continuous_subtype_val) :=
    ⟨H.map (ContinuousMap.subtypeVal U)⟩
  simpa only [p', q', Path.map_codRestrict] using hh

/-- Every path class in a smooth manifold has a finite concatenation of paths
whose constant extensions on the real line are smooth. -/
theorem exists_homotopic_concat_smoothPieces (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] {a b : X} (p : Path a b) :
    ∃ (n : ℕ) (z : Fin (n + 1) → X) (h₀ : z 0 = a) (h₁ : z (Fin.last n) = b)
      (Q : (k : Fin n) → Path (z k.castSucc) (z k.succ)),
      (∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ (Q k).extend) ∧
      p.Homotopic ((Path.concat z Q).cast h₀.symm h₁.symm) := by
  classical
  choose U hUo hmem hUsc hUjoin using fun z : X => exists_smooth_path_chartBall (E := E) z
  obtain ⟨n, t, ht0, htn, _, ht⟩ := p.exists_monotone_range_subpath_subset
    (U := U) (fun s => ⟨p s, p.continuous.continuousAt.preimage_mem_nhds
      ((hUo (p s)).mem_nhds (hmem (p s)))⟩)
  let z := p ∘ t
  let P (k : Fin n) : Path (z k.castSucc) (z k.succ) := p.subpath (t k.castSucc) (t k.succ)
  have hpieces (k : Fin n) :
      ∃ q : Path (z k.castSucc) (z k.succ), ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ q.extend ∧ (P k).Homotopic q := by
    obtain ⟨i, hi⟩ := ht k
    obtain ⟨q, hq, hqs⟩ := hUjoin i _ _ (hi ⟨0, (P k).source⟩) (hi ⟨1, (P k).target⟩)
    exact ⟨q, hqs, path_homotopic_of_simplyConnected (hUsc i) _ _ hi hq⟩
  choose Q hQs hPQ using hpieces
  have h₀ : z 0 = a := by simp only [z, Function.comp_apply, ht0, p.source]
  have h₁ : z (Fin.last n) = b := by simp only [z, Function.comp_apply, htn, p.target]
  refine ⟨n, z, h₀, h₁, Q, hQs, ?_⟩
  have h : (p.subpath (t 0) (t (Fin.last n))).Homotopic (Path.concat z Q) :=
    (Path.Homotopic.concat_subpath p t).symm.trans (Path.Homotopic.concat_hcomp z P Q hPQ)
  have hp : ∀ (u v : unitInterval) (hu : u = 0) (hv : v = 1),
      p = (p.subpath u v).cast (hu ▸ p.source).symm (hv ▸ p.target).symm := by
    rintro _ _ rfl rfl
    rw [Path.subpath_zero_one]
    rfl
  rw [hp _ _ ht0 htn]
  exact h.pathCast h₀.symm h₁.symm

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.exists_homotopic_concat_smoothPieces
