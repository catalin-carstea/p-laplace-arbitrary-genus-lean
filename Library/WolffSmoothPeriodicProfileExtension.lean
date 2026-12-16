import WolffSmoothChartExtension
import Proof.WolffModulatedLeadingProfile

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Extend the logarithm of a positive local coefficient, then recover
the original coefficient and positivity on the whole Euclidean space. -/
theorem exists_positive_smooth_eq_near_compact {γ : E → ℝ} {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hγ : ContDiffOn ℝ ∞ γ U) (hPos : ∀ x ∈ U, 0 < γ x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < g x) ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] γ := by
  have hlog : ContDiffOn ℝ ∞ (fun x => Real.log (γ x)) U :=
    hγ.log (fun x hx => (hPos x hx).ne')
  obtain ⟨v,hv,_,_,hEq⟩ := exists_contDiff_compactSupport_eq_near_compact hK hU hKU hlog
  refine ⟨Real.exp ∘ v, Real.contDiff_exp.comp hv,fun _ => Real.exp_pos _,fun x hx => ?_⟩
  filter_upwards [hEq x hx,hU.mem_nhds (hKU hx)] with y hy hUy
  exact (congrArg Real.exp hy).trans (Real.exp_log (hPos y hUy))

/-- Extend a smooth periodic joint profile from a protected chart.
Cutting off its difference from the leading profile keeps the exact
zero-wavelength profile on the whole Euclidean space. -/
theorem exists_smoothPeriodic_profile_eq_near_compact {p : ℝ} (hp : 1 < p)
    (b θ : E → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (V : ℝ × (E × ℝ) → ℝ) {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hV : ContDiffOn ℝ ∞ V ((fun z : ℝ × (E × ℝ) => z.2.1) ⁻¹' U))
    (hV₀ : ∀ q ∈ U, ∀ s, V (0,q,s) = modulatedLeadingProfile hp b θ (q,s))
    (hVper : ∀ h q, q ∈ U → Periodic (fun s => V (h,q,s)) (period p)) :
    ∃ W : ℝ × (E × ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) W ∧
      W.curry 0 = modulatedLeadingProfile hp b θ ∧
      (∀ h q, Periodic (fun s => W (h,q,s)) (period p)) ∧
      ∀ z : ℝ × (E × ℝ), z.2.1 ∈ K → W =ᶠ[𝓝 z] V := by
  obtain ⟨χ,hχ,_,hχone,_,hχU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  let L (z : ℝ × (E × ℝ)) := modulatedLeadingProfile hp b θ z.2
  let W (z : ℝ × (E × ℝ)) := L z + χ z.2.1 * (V z - L z)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L := (modulatedLeadingProfile_smooth hp hb hθ).comp contDiff_snd
  have hOrd : ((⊤ : ℕ∞) : ℕ∞ω) ≤ ∞ := by simp
  have hχs : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (E × ℝ) => χ z.2.1) :=
    (hχ.of_le hOrd).comp contDiff_snd.fst
  refine ⟨W,contDiff_iff_contDiffAt.mpr ?_,?_,?_,?_⟩
  · intro z
    by_cases hz : z.2.1 ∈ U
    · have hpre : IsOpen ((fun z : ℝ × (E × ℝ) => z.2.1) ⁻¹' U) :=
        hU.preimage continuous_snd.fst
      have hvAt := hV.contDiffAt (hpre.mem_nhds hz)
      exact hL.contDiffAt.add (hχs.contDiffAt.mul ((hvAt.of_le hOrd).sub hL.contDiffAt))
    · have hpre : IsOpen ((fun z : ℝ × (E × ℝ) => z.2.1) ⁻¹' (tsupport χ)ᶜ) :=
        (isClosed_tsupport χ).isOpen_compl.preimage continuous_snd.fst
      apply hL.contDiffAt.congr_of_eventuallyEq
      filter_upwards [hpre.mem_nhds (fun hz' => hz (hχU hz'))] with w hw
      simp only [W,image_eq_zero_of_notMem_tsupport hw,zero_mul,add_zero]
  · funext z
    change L (0,z) + χ z.1 * (V (0,z) - L (0,z)) = L (0,z)
    by_cases hz : z.1 ∈ U
    · rw [show V (0,z) = L (0,z) from hV₀ z.1 hz z.2,sub_self,mul_zero,add_zero]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hχU h)),zero_mul,add_zero]
  · intro h x s
    have hLp : L (h,x,s + period p) = L (h,x,s) := modulatedLeadingProfile_periodic hp b θ x s
    change L (h,x,s + period p) + χ x * (V (h,x,s + period p) - L (h,x,s + period p)) = _
    by_cases hx : x ∈ U
    · have hVp : V (h,x,s + period p) = V (h,x,s) := hVper h x hx s
      simp only [W,hLp,hVp]
    · have hc₀ := image_eq_zero_of_notMem_tsupport (fun h => hx (hχU h))
      simp only [W,hLp,hc₀,zero_mul,add_zero]
  · intro z hz
    have hAt : Tendsto (fun w : ℝ × (E × ℝ) => w.2.1) (𝓝 z) (𝓝 z.2.1) :=
      continuous_snd.fst.continuousAt
    filter_upwards [hAt.eventually (hχone z.2.1 hz)] with w hw
    rw [show W w = L w + χ w.2.1 * (V w - L w) from rfl,hw,one_mul]
    abel

/-- Extend a jointly smooth slow field by a single spatial cutoff.
Every wavelength slice has support in the same compact set. -/
theorem exists_parametric_smoothCutoff_eq_near_compact
    (g : ℝ × E → ℝ) {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hg : ContDiffOn ℝ ∞ g (Prod.snd ⁻¹' U)) :
    ∃ L : Set E, IsCompact L ∧ L ⊆ U ∧ ∃ f : ℝ × E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ h, tsupport (f.curry h) ⊆ L) ∧
      ∀ z : ℝ × E, z.2 ∈ K → f =ᶠ[𝓝 z] g := by
  obtain ⟨χ,hχ,_,hχone,hχc,hχU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  let f (z : ℝ × E) := χ z.2 * g z
  have hOrd : ((⊤ : ℕ∞) : ℕ∞ω) ≤ ∞ := by simp
  have hχs : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × E => χ z.2) :=
    (hχ.of_le hOrd).comp contDiff_snd
  refine ⟨tsupport χ,hχc,hχU,f,contDiff_iff_contDiffAt.mpr ?_,fun h => ?_,?_⟩
  · intro z
    by_cases hz : z.2 ∈ U
    · have hpre : IsOpen (Prod.snd ⁻¹' U : Set (ℝ × E)) := hU.preimage continuous_snd
      exact hχs.contDiffAt.mul ((hg.contDiffAt (hpre.mem_nhds hz)).of_le hOrd)
    · have hpre : IsOpen (Prod.snd ⁻¹' (tsupport χ)ᶜ : Set (ℝ × E)) :=
        (isClosed_tsupport χ).isOpen_compl.preimage continuous_snd
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hpre.mem_nhds (fun hz' => hz (hχU hz'))] with w hw
      simp only [f,image_eq_zero_of_notMem_tsupport (f := χ) hw,zero_mul]
  · exact tsupport_mul_subset_left (f := χ) (g := g.curry h)
  · intro z hz
    have ht : Tendsto (Prod.snd : ℝ × E → E) (𝓝 z) (𝓝 z.2) :=
      continuous_snd.continuousAt
    filter_upwards [ht.eventually (hχone z.2 hz)] with w hw
    simp only [f,hw,one_mul]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_positive_smooth_eq_near_compact
#print axioms PLaplaceGenus.Wolff.exists_smoothPeriodic_profile_eq_near_compact

#print axioms PLaplaceGenus.Wolff.exists_parametric_smoothCutoff_eq_near_compact
