import GNP5LoopsStar
import GNP5LoopsCover
import GNSpineSegments

/-!
# Star graphs over a proper map, I: the topological capture premise and planar stars

For `F : X → ℂ` and a planar star `L = ⋃ c ∈ s, [c₀, c]` whose rays meet only at the centre and
whose tips contain every branch value of `F` (in the sense of `GNP5LoopsCover`: `F` is injective
near every point not over `s`), the topological input of the star-graph construction is
`StarLoopsCapture F`: `F⁻¹ L` is path connected and every based loop at a point of `F⁻¹ L` is
homotopic to a loop inside `F⁻¹ L`.

* `GNChain.StarLoopsCapture`: the capture premise (proved elsewhere).
* `starSeg c₀ c`: the ray `[c₀, c]` with the flat parametrization `t ↦ c₀ + σ(t) • (c - c₀)`.
* `exists_generic_center`: in any nonempty open set there is a centre off a finite set `s` whose
  rays to the points of `s` meet only at the centre.
-/

noncomputable section
open Set Function Topology Filter MeasureTheory
open scoped Manifold ContDiff

namespace PLaplaceGenus.GNIntegrate

/-- The rays of a star pairwise meet only at the centre. -/
def StarRaysDisjoint (s : Finset ℂ) (c₀ : ℂ) : Prop :=
  ∀ c ∈ s, ∀ c' ∈ s, ∀ w ∈ segment ℝ c₀ c, w ∈ segment ℝ c₀ c' → w = c₀ ∨ c = c'

/-- **The capture premise.** For every star `L = ⋃ c ∈ s, [c₀, c]` with nonempty tip set `s`,
centre `c₀ ∉ s`, rays meeting only at the centre, and every branch value of `F` among the tips
(`F` is injective near every point not over `s`): `F⁻¹ L` is path connected, and every loop based
at a point of `F⁻¹ L` is homotopic to a loop inside `F⁻¹ L`. -/
def StarLoopsCapture {X : Type*} [TopologicalSpace X] (F : X → ℂ) : Prop :=
  ∀ (s : Finset ℂ) (c₀ : ℂ), s.Nonempty → c₀ ∉ s →
    (∀ q, F q ∉ (s : Set ℂ) → ∃ U ∈ 𝓝 q, InjOn F U) → StarRaysDisjoint s c₀ →
    IsPathConnected (F ⁻¹' ⋃ c ∈ s, segment ℝ c₀ c) ∧
    ∀ x₀ ∈ F ⁻¹' ⋃ c ∈ s, segment ℝ c₀ c, ∀ γ : Path x₀ x₀, ∃ γ' : Path x₀ x₀,
      range γ' ⊆ F ⁻¹' (⋃ c ∈ s, segment ℝ c₀ c) ∧ γ.Homotopic γ'

/-- The flat parametrization of the ray `[c₀, c]`. -/
def starSeg (c₀ c : ℂ) (t : ℝ) : ℂ := c₀ + Real.smoothTransition t • (c - c₀)

theorem starSeg_mem_segment (c₀ c : ℂ) (t : ℝ) : starSeg c₀ c t ∈ segment ℝ c₀ c := by
  rw [segment_eq_image']
  exact ⟨_, smoothTransition_mem_Icc t, rfl⟩

theorem contDiff_starSeg (c₀ c : ℂ) : ContDiff ℝ ∞ (starSeg c₀ c) :=
  contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)

theorem continuous_starSeg (c₀ c : ℂ) : Continuous (starSeg c₀ c) :=
  (contDiff_starSeg c₀ c).continuous

theorem starSeg_of_nonpos (c₀ c : ℂ) {t : ℝ} (ht : t ≤ 0) : starSeg c₀ c t = c₀ := by
  simp [starSeg, Real.smoothTransition.zero_of_nonpos ht]

theorem starSeg_of_one_le (c₀ c : ℂ) {t : ℝ} (ht : 1 ≤ t) : starSeg c₀ c t = c := by
  simp [starSeg, Real.smoothTransition.one_of_one_le ht]

theorem starSeg_zero (c₀ c : ℂ) : starSeg c₀ c 0 = c₀ := starSeg_of_nonpos c₀ c le_rfl

theorem starSeg_one (c₀ c : ℂ) : starSeg c₀ c 1 = c := starSeg_of_one_le c₀ c le_rfl

theorem starSeg_ne_center (c₀ c : ℂ) (hc : c ≠ c₀) {t : ℝ} (ht : 0 < t) :
    starSeg c₀ c t ≠ c₀ := by
  intro h
  simp only [starSeg, add_eq_left] at h
  exact smul_ne_zero (Real.smoothTransition.pos_of_pos ht).ne' (sub_ne_zero.mpr hc) h

theorem starSeg_ne_tip (c₀ c : ℂ) (hc : c ≠ c₀) {t : ℝ} (ht : t < 1) :
    starSeg c₀ c t ≠ c := by
  intro h
  have h' : Real.smoothTransition t • (c - c₀) = (1 : ℝ) • (c - c₀) := by
    rw [one_smul]
    exact eq_sub_of_add_eq' h
  have := smul_left_injective ℝ (sub_ne_zero.mpr hc) h'
  exact (Real.smoothTransition.lt_one_of_lt_one ht).ne this

theorem starSeg_injOn (c₀ c : ℂ) (hc : c ≠ c₀) : InjOn (starSeg c₀ c) (Icc 0 1) := by
  intro s hs t ht hst
  simp only [starSeg, add_right_inj] at hst
  exact PeriodTopology.smoothTransition_strictMonoOn.injOn hs ht
    (smul_left_injective ℝ (sub_ne_zero.mpr hc) hst)

theorem exists_starSeg_eq (c₀ c : ℂ) {w : ℂ} (hw : w ∈ segment ℝ c₀ c) :
    ∃ t ∈ Icc (0 : ℝ) 1, starSeg c₀ c t = w := by
  rw [segment_eq_image'] at hw
  obtain ⟨θ, hθ, rfl⟩ := hw
  obtain ⟨t, ht, hσ⟩ := intermediate_value_Icc zero_le_one
    Real.smoothTransition.continuous.continuousOn
    (by rw [Real.smoothTransition.zero, Real.smoothTransition.one]; exact hθ)
  exact ⟨t, ht, by simp only [starSeg, hσ]⟩

/-- The flat ray has nonzero velocity on `(0,1)`. -/
theorem hasDerivAt_starSeg_ne (c₀ c : ℂ) (hc : c ≠ c₀) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ v : ℂ, v ≠ 0 ∧ HasDerivAt (starSeg c₀ c) v t := by
  obtain ⟨d, hd, hσ⟩ := hasDerivAt_smoothTransition_pos ht
  exact ⟨d • (c - c₀), smul_ne_zero hd.ne' (sub_ne_zero.mpr hc),
    (hσ.smul_const (c - c₀)).const_add c₀⟩

/-- Before its tip, a ray of a star with disjoint rays avoids all tips. -/
theorem starSeg_notMem (s : Finset ℂ) (c₀ : ℂ) (hc₀ : c₀ ∉ s) (hdis : StarRaysDisjoint s c₀)
    {c : ℂ} (hc : c ∈ s) {t : ℝ} (ht : t < 1) : starSeg c₀ c t ∉ (s : Set ℂ) := by
  intro hw
  have hcc : c ≠ c₀ := fun h => hc₀ (h ▸ hc)
  rcases hdis c hc _ hw _ (starSeg_mem_segment c₀ c t) (right_mem_segment ℝ c₀ _) with h | h
  · exact hc₀ (h ▸ hw)
  · exact starSeg_ne_tip c₀ c hcc ht (h ▸ rfl)

/-- An interior point of a ray of a star with disjoint rays determines the ray and the
parameter. -/
theorem starSeg_eq_interior (s : Finset ℂ) (c₀ : ℂ) (hc₀ : c₀ ∉ s) (hdis : StarRaysDisjoint s c₀)
    {c c' : ℂ} (hc : c ∈ s) (hc' : c' ∈ s) {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (h : starSeg c₀ c' u = starSeg c₀ c t) : c' = c ∧ u = t := by
  have hcc : c ≠ c₀ := fun h => hc₀ (h ▸ hc)
  rcases hdis c hc c' hc' _ (starSeg_mem_segment c₀ c t) (h ▸ starSeg_mem_segment c₀ c' u)
    with h0 | h0
  · exact absurd h0 (starSeg_ne_center c₀ c hcc ht.1)
  · subst h0
    exact ⟨rfl, starSeg_injOn c₀ c hcc hu (Ioo_subset_Icc_self ht) h⟩

/-- A line through two points of `ℂ` is null. -/
theorem volume_line_eq_zero (c c' : ℂ) : volume (line[ℝ, c, c'] : Set ℂ) = 0 := by
  refine Measure.addHaar_affineSubspace volume _ ?_
  intro htop
  have hdir := congrArg AffineSubspace.direction htop
  rw [direction_affineSpan, AffineSubspace.direction_top, vectorSpan_pair] at hdir
  have h1 : Module.finrank ℝ (Submodule.span ℝ {c -ᵥ c'}) ≤ 1 :=
    (finrank_span_le_card ({c -ᵥ c'} : Set ℂ)).trans (by simp)
  rw [hdir, finrank_top, Complex.finrank_real_complex] at h1
  omega

/-- **A generic centre.** Every nonempty open `U ⊆ ℂ` contains a point `c₀ ∉ s` whose rays to
the points of `s` meet only at `c₀`. -/
theorem exists_generic_center (s : Finset ℂ) {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ c₀ ∈ U, c₀ ∉ s ∧ StarRaysDisjoint s c₀ := by
  classical
  set N : Set ℂ := (s : Set ℂ) ∪ ⋃ c ∈ s, ⋃ c' ∈ s, (line[ℝ, c, c'] : Set ℂ) ∩ {_x | c ≠ c'}
  have hN : volume N = 0 := by
    refine measure_union_null (s.finite_toSet.measure_zero _) ?_
    refine (measure_biUnion_null_iff s.finite_toSet.countable).mpr fun c _ => ?_
    refine (measure_biUnion_null_iff s.finite_toSet.countable).mpr fun c' _ => ?_
    exact measure_mono_null inter_subset_left (volume_line_eq_zero c c')
  have hUN : ¬ U ⊆ N := fun h => (hU.measure_pos volume hne).ne' (measure_mono_null h hN)
  obtain ⟨c₀, hc₀U, hc₀N⟩ := not_subset.mp hUN
  refine ⟨c₀, hc₀U, fun h => hc₀N (Or.inl h), ?_⟩
  intro c hc c' hc' w hw hw'
  by_contra hcon
  obtain ⟨hwc₀, hne'⟩ := not_or.mp hcon
  rw [segment_eq_image'] at hw hw'
  obtain ⟨a, ha, rfl⟩ := hw
  obtain ⟨b, hb, hab⟩ := hw'
  have ha0 : a ≠ 0 := by rintro rfl; simp at hwc₀
  have hab' : (a : ℂ) * (c - c₀) = (b : ℂ) * (c' - c₀) := by
    have := hab
    simp only [Complex.real_smul] at this
    linear_combination -this
  have hba : (b : ℂ) - a ≠ 0 := by
    intro h0
    have hb' : (b : ℂ) = a := by linear_combination h0
    rw [hb'] at hab'
    exact hne' (by
      have := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha0) hab'
      linear_combination this)
  apply hc₀N
  refine Or.inr (mem_iUnion₂.mpr ⟨c, hc, mem_iUnion₂.mpr ⟨c', hc', ?_, hne'⟩⟩)
  have hmem := AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) (b / (b - a)) c c'
  have heq : c₀ = AffineMap.lineMap c c' (b / (b - a) : ℝ) := by
    rw [AffineMap.lineMap_apply_module]
    simp only [Complex.real_smul]
    push_cast
    field_simp
    linear_combination hab'
  rw [heq]
  exact hmem

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.starSeg_notMem
#print axioms PLaplaceGenus.GNIntegrate.starSeg_eq_interior
#print axioms PLaplaceGenus.GNIntegrate.exists_starSeg_eq
#print axioms PLaplaceGenus.GNIntegrate.hasDerivAt_starSeg_ne
#print axioms PLaplaceGenus.GNIntegrate.volume_line_eq_zero
#print axioms PLaplaceGenus.GNIntegrate.exists_generic_center
