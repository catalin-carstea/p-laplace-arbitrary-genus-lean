import TauCeti.Analysis.Sobolev.Embedding
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Kernel

open Filter MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace PLaplaceGenus

/-- An existing weak derivative is unchanged when both its value and gradient
satisfy the integrability requirements for a different Sobolev exponent. -/
theorem exists_W1p_exponentUpgrade
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [OpensMeasurableSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : W1p μ Ω p)
    (hv : MemLp (W1p.value u : E → ℝ) q (μ.restrict Ω))
    (hg : MemLp (W1p.gradient u : E → E) q (μ.restrict Ω)) :
    ∃ v : W1p μ Ω q,
      (W1p.value v : E → ℝ) =ᵐ[μ.restrict Ω] W1p.value u ∧
      (W1p.gradient v : E → E) =ᵐ[μ.restrict Ω] W1p.gradient u := by
  let v := hv.toLp (W1p.value u)
  let g := hg.toLp (W1p.gradient u)
  have hv' : (v : E → ℝ) =ᵐ[μ.restrict Ω] W1p.value u := hv.coeFn_toLp
  have hg' : (g : E → E) =ᵐ[μ.restrict Ω] W1p.gradient u := hg.coeFn_toLp
  have hD : HasWeakFDerivOn μ Ω v (fun x => innerSL ℝ (g x)) :=
    ((W1p.hasWeakFDerivOn u).congr_ae hv'.symm).congr_ae_deriv
      (hg'.symm.fun_comp (innerSL ℝ (E := E)))
  exact ⟨W1p.mk v g hD, by simpa only [W1p.value_mk] using hv',
    by simpa only [W1p.gradient_mk] using hg'⟩

/-- In dimension two, the Sobolev embedding gives square integrability of a
subquadratic zero-trace Sobolev value carried by a finite-measure set. -/
theorem memLp_two_W1p_value_of_zeroTrace_finrank_two_of_ae_eq_zero
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 2) (hDim : Module.finrank ℝ E = 2)
    {u : W1p μ Ω p} (hu : u ∈ w1p0Submodule μ Ω p)
    {s : Set E} (hs : (μ.restrict Ω) s ≠ ⊤)
    (hzero : ∀ᵐ x ∂μ.restrict Ω, x ∉ s → W1p.value u x = 0) :
    MemLp (W1p.value u : E → ℝ) 2 (μ.restrict Ω) := by
  let r : ℝ≥0∞ := p⁻¹ - (2 : ℝ≥0∞)⁻¹
  let pstar := r⁻¹
  have hr : 0 < r := tsub_pos_of_lt (ENNReal.inv_lt_inv.mpr hp)
  have hpstar : pstar ≠ ⊤ := ENNReal.inv_ne_top.mpr hr.ne'
  have hexp : pstar⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹ := by
    rw [hDim]
    change r⁻¹⁻¹ + (2 : ℝ≥0∞)⁻¹ = p⁻¹
    rw [inv_inv]
    exact tsub_add_cancel_of_le (ENNReal.inv_le_inv.mpr hp.le)
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hr2 : r ≤ (2 : ℝ≥0∞)⁻¹ := by
    have h := tsub_le_tsub_right (ENNReal.inv_le_one.mpr hp1) ((2 : ℝ≥0∞)⁻¹)
    exact h.trans (by norm_num)
  have hle : 2 ≤ pstar := by
    simpa only [pstar, inv_inv] using (ENNReal.inv_le_inv.mpr hr2)
  have hind : s.indicator (W1p.value u) =ᵐ[μ.restrict Ω] W1p.value u :=
    hzero.mono fun x hx => by
      by_cases hxs : x ∈ s
      · exact Set.indicator_of_mem hxs _
      · rw [Set.indicator_of_notMem hxs, hx hxs]
  have hstar := W1p.memLp_value_of_mem_w1p0Submodule hpstar hexp hu
  have hstar' := (memLp_congr_ae hind).mpr hstar
  exact (memLp_congr_ae hind).mp (hstar'.mono_exponent_of_measure_support_ne_top
    (fun _ hx => Set.indicator_of_notMem hx _) hs hle)

/-- On a finite-measure domain in dimension two, every subquadratic zero-trace
Sobolev value is square integrable. -/
theorem memLp_two_W1p_value_of_zeroTrace_finrank_two
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    [IsFiniteMeasure (μ.restrict (Ω : Set E))]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 2) (hDim : Module.finrank ℝ E = 2)
    {u : W1p μ Ω p} (hu : u ∈ w1p0Submodule μ Ω p) :
    MemLp (W1p.value u : E → ℝ) 2 (μ.restrict Ω) :=
  memLp_two_W1p_value_of_zeroTrace_finrank_two_of_ae_eq_zero hp hDim hu
    (s := Set.univ) (measure_ne_top _ _) (Eventually.of_forall fun _ hx => (hx trivial).elim)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- For a zero-trace subquadratic Sobolev function in dimension two, square
integrability of the gradient suffices to recover a (W^{1,2}) representative. -/
theorem exists_W1p_two_of_memLp_gradient_of_zeroTrace_finrank_two
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    [IsFiniteMeasure (μ.restrict (Ω : Set E))]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 2) (hDim : Module.finrank ℝ E = 2)
    {u : W1p μ Ω p} (hu : u ∈ w1p0Submodule μ Ω p)
    (hg : MemLp (W1p.gradient u : E → E) 2 (μ.restrict Ω)) :
    ∃ v : W1p μ Ω 2,
      (W1p.value v : E → ℝ) =ᵐ[μ.restrict Ω] W1p.value u ∧
      (W1p.gradient v : E → E) =ᵐ[μ.restrict Ω] W1p.gradient u :=
  exists_W1p_exponentUpgrade u (memLp_two_W1p_value_of_zeroTrace_finrank_two hp hDim hu) hg

/-- Upgrading the exponent of a zero-trace function and extending by zero
can be done together. The resulting whole-space weak gradient is the
zero extension of the original one. -/
theorem exists_W1p_zeroExtension_exponentUpgrade
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : W1p μ Ω p) (hu : u ∈ w1p0Submodule μ Ω p)
    (hv : MemLp (W1p.value u : E → ℝ) q (μ.restrict Ω))
    (hg : MemLp (W1p.gradient u : E → E) q (μ.restrict Ω)) :
    ∃ w : W1p μ ⊤ q,
      (W1p.value w : E → ℝ) =ᵐ[μ] (Ω : Set E).indicator (W1p.value u) ∧
      (W1p.gradient w : E → E) =ᵐ[μ] (Ω : Set E).indicator (W1p.gradient u) := by
  let u₀ : W1p0 μ Ω p := ⟨u, (ClosedSubmodule.mem_toSubmodule_iff _ _).mpr hu⟩
  let ext : W1p μ ⊤ p := W1p0.extendByZeroL le_top u₀
  have hmeas : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hsub : (Ω : Set E) ⊆ ((⊤ : Opens E) : Set E) := SetLike.coe_subset_coe.mpr le_top
  have hval : (W1p.value ext : E → ℝ) =ᵐ[μ] (Ω : Set E).indicator (W1p.value u) := by
    change (W1p.value (W1p0.extendByZeroL le_top u₀ : W1p μ ⊤ p) : E → ℝ) =ᵐ[μ] _
    rw [W1p0.value_extendByZeroL]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      coeFn_extendByZeroLpₗᵢ ℝ hmeas.nullMeasurableSet hsub (W1p.value u)
  have hgrad : (W1p.gradient ext : E → E) =ᵐ[μ] (Ω : Set E).indicator (W1p.gradient u) := by
    change (W1p.gradient (W1p0.extendByZeroL le_top u₀ : W1p μ ⊤ p) : E → E) =ᵐ[μ] _
    rw [W1p0.gradient_extendByZeroL]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      coeFn_extendByZeroLpₗᵢ ℝ hmeas.nullMeasurableSet hsub (W1p.gradient u)
  have hv' : MemLp (W1p.value ext : E → ℝ) q μ :=
    (memLp_congr_ae hval.symm).mp ((memLp_indicator_iff_restrict hmeas.nullMeasurableSet).mpr hv)
  have hg' : MemLp (W1p.gradient ext : E → E) q μ :=
    (memLp_congr_ae hgrad.symm).mp ((memLp_indicator_iff_restrict hmeas.nullMeasurableSet).mpr hg)
  obtain ⟨w, hwv, hwg⟩ := exists_W1p_exponentUpgrade ext
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hv')
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hg')
  have hwv' : (W1p.value w : E → ℝ) =ᵐ[μ] W1p.value ext := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hwv
  have hwg' : (W1p.gradient w : E → E) =ᵐ[μ] W1p.gradient ext := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hwg
  exact ⟨w, hwv'.trans hval, hwg'.trans hgrad⟩

set_option maxHeartbeats 1000000 in
/-- The upgrade preserves zero trace on a half-space, by restricting
the upgraded whole-space zero extension. -/
theorem exists_W1p_exponentUpgrade_preserves_zeroTrace_halfSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq : q ≠ ⊤) (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) a) p)
    (hu : u ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) p)
    (hv : MemLp (W1p.value u) q (volume.restrict (normalHalfSpace (E := E) a)))
    (hg : MemLp (W1p.gradient u) q (volume.restrict (normalHalfSpace (E := E) a))) :
    ∃ v : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) a) q,
      v ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) q ∧
      W1p.value v =ᵐ[volume.restrict (normalHalfSpace (E := E) a)] W1p.value u ∧
      W1p.gradient v =ᵐ[volume.restrict (normalHalfSpace (E := E) a)] W1p.gradient u := by
  let H := normalHalfSpace (E := E) a
  obtain ⟨w, hwv, hwg⟩ := exists_W1p_zeroExtension_exponentUpgrade u hu hv hg
  let v := W1p.restrictL (le_top : H ≤ ⊤) w
  have hvanishing : ∀ᵐ x ∂volume, x ∉ H → W1p.value w x = 0 :=
    hwv.mono fun x hx hxo => hx.trans (Set.indicator_of_notMem hxo _)
  refine ⟨v, W1p.restrictL_mem_w1p0Submodule_normalHalfSpace hq a w hvanishing, ?_, ?_⟩
  · filter_upwards [W1p.value_restrictL_ae (le_top : H ≤ ⊤) w,
      ae_restrict_of_ae (s := (H : Set _)) hwv, ae_restrict_mem H.isOpen.measurableSet] with x h hx hxH
    exact h.trans (hx.trans (Set.indicator_of_mem hxH _))
  · filter_upwards [W1p.gradient_restrictL_ae (le_top : H ≤ ⊤) w,
      ae_restrict_of_ae (s := (H : Set _)) hwg, ae_restrict_mem H.isOpen.measurableSet] with x h hx hxH
    exact h.trans (hx.trans (Set.indicator_of_mem hxH _))


/-- In a planar half-space, a subquadratic zero-trace function with square
integrable gradient and a value carried by a finite-measure set upgrades to a
quadratic zero-trace function with the same value and gradient. -/
theorem exists_W1p_two_of_memLp_gradient_preserves_zeroTrace_halfSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 2)
    (hDim : Module.finrank ℝ (WithLp 2 (ℝ × E)) = 2) (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) a) p)
    (hu : u ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) p)
    {s : Set (WithLp 2 (ℝ × E))}
    (hs : (volume.restrict (normalHalfSpace (E := E) a)) s ≠ ⊤)
    (hzero : ∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) a), x ∉ s → W1p.value u x = 0)
    (hg : MemLp (W1p.gradient u) 2 (volume.restrict (normalHalfSpace (E := E) a))) :
    ∃ v : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) a) 2,
      v ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) 2 ∧
      W1p.value v =ᵐ[volume.restrict (normalHalfSpace (E := E) a)] W1p.value u ∧
      W1p.gradient v =ᵐ[volume.restrict (normalHalfSpace (E := E) a)] W1p.gradient u :=
  exists_W1p_exponentUpgrade_preserves_zeroTrace_halfSpace ENNReal.ofNat_ne_top a u hu
    (memLp_two_W1p_value_of_zeroTrace_finrank_two_of_ae_eq_zero hp hDim hu hs hzero) hg

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_W1p_exponentUpgrade
#print axioms PLaplaceGenus.memLp_two_W1p_value_of_zeroTrace_finrank_two
#print axioms PLaplaceGenus.exists_W1p_two_of_memLp_gradient_of_zeroTrace_finrank_two

#print axioms PLaplaceGenus.exists_W1p_zeroExtension_exponentUpgrade
#print axioms PLaplaceGenus.exists_W1p_exponentUpgrade_preserves_zeroTrace_halfSpace

#print axioms PLaplaceGenus.memLp_two_W1p_value_of_zeroTrace_finrank_two_of_ae_eq_zero
#print axioms PLaplaceGenus.exists_W1p_two_of_memLp_gradient_preserves_zeroTrace_halfSpace
