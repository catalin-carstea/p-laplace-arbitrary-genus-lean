import UniformTimeDerivative
import FluxFrechet
import ConductivityContinuity

open Matrix Filter Set
open scoped Topology

namespace PLaplaceGenus

private abbrev Parameters := Mat₂ × (Covector × Covector)

private def displacedCovector (z : ℝ × Parameters) : Covector :=
  z.2.2.1 + z.1 • z.2.2.2

private theorem continuous_displacedCovector : Continuous displacedCovector :=
  continuous_snd.snd.fst.add (continuous_fst.smul continuous_snd.snd.snd)

private theorem exists_displacedCovector_ne_zero {K : Set Parameters} (hK : IsCompact K)
    (ha : ∀ x ∈ K, x.2.1 ≠ 0) :
    ∃ r > 0, ∀ t ∈ Icc (-r) r, ∀ x ∈ K, displacedCovector (t, x) ≠ 0 := by
  let U : Set (ℝ × Parameters) := displacedCovector ⁻¹' ({0} : Set Covector)ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage continuous_displacedCovector
  have hn : U ∈ 𝓝ˢ[(univ : Set ℝ) ×ˢ K] (({0} : Set ℝ) ×ˢ K) := by
    refine mem_nhdsSetWithin.mpr ⟨U, hU, ?_, inter_subset_left⟩
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have ht₀ : t = 0 := ht
    subst t
    change displacedCovector (0, x) ≠ 0
    simpa [displacedCovector] using ha x hx
  obtain ⟨u, hu, hprod⟩ := generalized_tube_lemma_left isCompact_singleton hK hn
  rw [nhdsSetWithin_singleton, nhdsWithin_univ] at hu
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨R / 2, by positivity, ?_⟩
  intro t ht x hx
  have habs : |t| < R := (abs_le.mpr ht).trans_lt (by linarith)
  have hmem : t ∈ Metric.ball (0 : ℝ) R := by
    simpa [Metric.mem_ball, Real.dist_eq] using habs
  exact hprod ⟨hball hmem, hx⟩

/-- The directional flux quotients converge uniformly over a compact family
of metrics and covectors whose backgrounds avoid zero. -/
theorem exists_uniform_directional_flux_quotient_bound (p : ℝ)
    {K : Set (Mat₂ × (Covector × Covector))} (hK : IsCompact K)
    (hG : ∀ x ∈ K, x.1.PosDef) (ha : ∀ x ∈ K, x.2.1 ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, 0 < |t| → |t| < δ → ∀ x ∈ K,
      ‖t⁻¹ • (fluxVector p x.1 (x.2.1 + t • x.2.2) - fluxVector p x.1 x.2.1) -
        conductivity p x.1 x.2.1 *ᵥ x.2.2‖ ≤ ε := by
  obtain ⟨r, hr, hne⟩ := exists_displacedCovector_ne_zero hK ha
  let v (z : ℝ × Parameters) : Covector := fluxVector p z.2.1 (displacedCovector z)
  let dv (z : ℝ × Parameters) : Covector :=
    conductivity p z.2.1 (displacedCovector z) *ᵥ z.2.2.2
  have hcv₀ : ContinuousOn (fun z : ℝ × Parameters => conductivity p z.2.1 (displacedCovector z))
      (Icc (-r) r ×ˢ K) :=
    continuousOn_conductivity_comp p continuous_snd.fst.continuousOn
      continuous_displacedCovector.continuousOn (fun _ hz => hG _ hz.2)
      (fun z hz => hne z.1 hz.1 z.2 hz.2)
  have hmul : Continuous (fun z : Mat₂ × Covector => z.1 *ᵥ z.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hdir : ContinuousOn (fun z : ℝ × Parameters => z.2.2.2) (Icc (-r) r ×ˢ K) :=
    continuous_snd.snd.snd.continuousOn
  have hcv : ContinuousOn dv (Icc (-r) r ×ˢ K) :=
    Continuous.comp_continuousOn
      (f := fun z : ℝ × Parameters => (conductivity p z.2.1 (displacedCovector z), z.2.2.2))
      (g := fun z : Mat₂ × Covector => z.1 *ᵥ z.2) hmul (hcv₀.prodMk hdir)
  have hv : ∀ x ∈ K, ∀ t ∈ Ioo (-r) r,
      HasDerivAt (fun s => v (s, x)) (dv (t, x)) t := by
    intro x hx t ht
    have hline : HasDerivAt (fun s : ℝ => displacedCovector (s, x)) x.2.2 t := by
      simpa [displacedCovector] using ((hasDerivAt_id t).smul_const x.2.2).const_add x.2.1
    have hder := hasFDerivAt_fluxVector p (hG x hx) (hne t (Ioo_subset_Icc_self ht) x hx)
    have hcomp := hder.comp_hasDerivAt t hline
    exact hcomp
  obtain ⟨δ, hδ, hrem⟩ :=
    exists_uniform_time_derivative_remainder_bound (v := v) (dv := dv) hK hr hcv hv hε
  refine ⟨δ, hδ, fun t ht htd x hx => ?_⟩
  have ht₀ : t ≠ 0 := abs_pos.mp ht
  have h := hrem t htd x hx
  have hrewrite :
      t⁻¹ • (v (t, x) - v (0, x)) - dv (0, x) =
        t⁻¹ • (v (t, x) - v (0, x) - t • dv (0, x)) := by
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ ht₀, one_smul]
  have hquot : ‖t⁻¹ • (v (t, x) - v (0, x)) - dv (0, x)‖ ≤ ε := by
    rw [hrewrite, norm_smul, Real.norm_eq_abs, abs_inv]
    calc
      _ ≤ |t|⁻¹ * (ε * |t|) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)
      _ = ε := by field_simp
  simpa [v, dv, displacedCovector] using hquot

/-- At a fixed positive-definite metric, the quotient estimate is uniform
over any compact family of noncritical backgrounds and directions. -/
theorem exists_uniform_directional_flux_quotient_bound_const_metric (p : ℝ)
    {G : Mat₂} (hG : G.PosDef) {K : Set (Covector × Covector)} (hK : IsCompact K)
    (ha : ∀ x ∈ K, x.1 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, 0 < |t| → |t| < δ → ∀ x ∈ K,
      ‖t⁻¹ • (fluxVector p G (x.1 + t • x.2) - fluxVector p G x.1) -
        conductivity p G x.1 *ᵥ x.2‖ ≤ ε := by
  let i : Covector × Covector → Parameters := fun x => (G, x)
  have hi : Continuous i := continuous_const.prodMk continuous_id
  have hKG : ∀ x ∈ i '' K, x.1.PosDef := by
    rintro _ ⟨x, _, rfl⟩
    exact hG
  have hKa : ∀ x ∈ i '' K, x.2.1 ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ha x hx
  obtain ⟨δ, hδ, h⟩ :=
    exists_uniform_directional_flux_quotient_bound p (hK.image hi) hKG hKa hε
  exact ⟨δ, hδ, fun t ht ht' x hx => h t ht ht' (i x) (mem_image_of_mem i hx)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_uniform_directional_flux_quotient_bound
#print axioms PLaplaceGenus.exists_uniform_directional_flux_quotient_bound_const_metric
