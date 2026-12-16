import WolffDevelopingForcingFromReads
import WolffModulatedPhysicalRead
import Proof.WolffAdaptedResidualComposition
import Proof.WolffParametricPhysicalCoefficients
import Proof.WolffResidualSmoothMultiplier
import Mathlib.Topology.Order.LeftRightNhds

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace Matrix TauCeti
open scoped ContDiff ENNReal Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)

/-- Compatible reads of the actual normalized background divergence give
one physical forcing graph over the wavelength-dependent surface atlas.
Its order is the order of the vanishing joint residual jets. -/
theorem exists_parametric_pzero_forcingOnAtlas
    {ι M : Type*} [Fintype ι] [MeasurableSpace M] {p : ℝ} (hp : 1 < p)
    (b θ : ι → ℝ × E → ℝ) (γ : ι → E → ℝ) (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (hθ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (θ i))
    (J : ι → E → E) (V : ι → ℝ × (ℝ × (E × ℝ)) → ℝ)
    (U K : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i)
    (N : ℕ)
    (μ : ℝ → Measure M) [∀ h, IsFiniteMeasure (μ h)]
    (Ω : ℝ → ι → Opens E) (A : ∀ h, DevelopingScalarAtlas (μ h) (Ω h))
    (L : ∀ h i, Lp ℝ 2 (μ h) →L[ℝ] ChartValue (Ω h i))
    (hL : ∀ h v i, (L h i v : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω h i)]
      (v : M → ℝ) ∘ (A h).read i)
    (β : ℝ → ι → E → E) (P : ℝ → ι → E → Mat₂)
    {ε A₀ W : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA₀ : 1 ≤ A₀)
    (hμ : ∀ h ∈ Ioc (0 : ℝ) ε, ((μ h) univ).toReal ^ (2⁻¹ : ℝ) ≤ W)
    (hfinite : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, IsFiniteMeasure ((volume : Measure E).restrict (Ω h i)))
    (hβmeas : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, Measurable (β h i))
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiffOn ℝ 3 (β h i) (Ω h i) ∧
      MapsTo (β h i) (Ω h i) (K i) ∧ ∀ x ∈ Ω h i,
        ‖iteratedFDeriv ℝ 1 (β h i) x‖ ≤ A₀ ∧ h * ‖iteratedFDeriv ℝ 2 (β h i) x‖ ≤ A₀)
    (hInv : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i x, x ∈ Ω h i →
      wolffDevelopedAdaptedMap hp h ((b i).curry h) ((θ i).curry h) (β h i x) = x)
    (hP : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i x, x ∈ Ω h i →
      P h i x = parametricAdaptedJacobian hp (b i) (θ i)
        (h,β h i x,(β h i x) 1/h)) :
    let R (i : ι) (z : ℝ × (E × ℝ)) := jointProfileResidual p (J i)
      (wolffDevelopedLogConductivity (γ i)) wolffDevelopedProfileDirection ((V i).curry z.1) z
    let read (h : ℝ) (i : ι) := wolffAdaptedPzeroRead p h (Real.sqrt (p-1))
      (J i) ((V i).curry h) (γ i) (β h i) (P h i)
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (R i)) →
    (∀ i h q, Periodic (fun s => R i (h,q,s)) (period p)) →
    (∀ i q, q ∈ U i → ∀ s n, n ≤ N → iteratedDeriv n (fun h => R i (h,q,s)) 0 = 0) →
    (∀ h ∈ Ioc (0 : ℝ) ε, ∀ i j,
      read h i =ᵐ[(volume : Measure E).restrict ((A h).overlap i j)] read h j) →
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0 : ℝ) η,
      ∃ err : ChartSobolevGraph (Ω h) 2 (L h),
        (∀ i, (Wkp.value 2 (err.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω h i)] read h i) ∧
        normalizedSurfaceGraphNorm h err ≤ C * h^N := by
  intro R read hR hRper hRzero hOverlap
  classical
  choose r hr _ σ hσsmooth hσper hσread using fun i =>
    exists_parametric_normalizedResidual_multiplier hp (b i) (θ i) (hb i) (hθ i) (hK i)
  have hAll : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, h ∈ Ioc (0 : ℝ) (r i) :=
    Filter.eventually_all.mpr fun i => mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨r i,hr i,Subset.rfl⟩
  obtain ⟨δ,hδ,hδsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hAll
  have hσ (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (σ i * R i) := (hσsmooth i).mul (hR i)
  have hσp (i : ι) (h : ℝ) (q : E) :
      Periodic (fun s => (σ i * R i) (h,q,s)) (period p) := (hσper i h q).mul (hRper i h q)
  have hσ₀ (i : ι) (q : E) (hq : q ∈ U i) (s : ℝ) (n : ℕ) (hn : n ≤ N) :
      iteratedDeriv n (fun h => (σ i * R i) (h,q,s)) 0 = 0 := by
    have hk (F : ℝ × (E × ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
        ContDiffAt ℝ n (fun h => F (h,q,s)) 0 :=
      ((hF.comp (contDiff_id.prodMk contDiff_const)).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    exact iteratedDeriv_mul_eq_zero_of_right_jet (hk (σ i) (hσsmooth i)) (hk (R i) (hR i))
      (fun d hd => hRzero i q hq s d (hd.trans hn))
  let η := min ε δ
  have hη : 0 < η := lt_min hε hδ
  have hηε : η ≤ ε := min_le_left _ _
  have hdom (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) η) : h ∈ Ioc (0 : ℝ) ε :=
    ⟨hh.1,hh.2.trans hηε⟩
  obtain ⟨B,hB,hjet⟩ := exists_adaptedResidual_scaledJetBound (fun i => σ i * R i) hσ
    (fun _ => Y) U K hU hK hKU (period_pos hp) hσp N hσ₀ β
    (fun h i => (Ω h i : Set E)) (hηε.trans hε₁) hA₀
    (fun h _ i => (Ω h i).isOpen) (fun h hh => hβ h (hdom h hh))
  let C := Real.sqrt (W^2 + (3 : ℝ) * (Fintype.card ι * W^2))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨η,hη,hηε,C*B,mul_nonneg hC hB,fun h hh => ?_⟩
  let f (i : ι) := ((fun q => (σ i * R i) (h,q)) ∘ fastPhaseGraph Y h) ∘ β h i
  have hf (i : ι) : Measurable (f i) :=
    ((((hσ i).continuous.comp (continuous_const.prodMk continuous_id)).comp
      (fastPhaseGraph Y h).continuous).measurable).comp (hβmeas h (hdom h hh) i)
  have he (i : ι) : EqOn (read h i) (f i) (Ω h i) := by
    intro x hx
    have hσe := hσread i h (hδsub ⟨hh.1,hh.2.trans (min_le_right _ _)⟩ i) _
      ((hβ h (hdom h hh) i).2.1 hx)
    exact wolffAdaptedPzeroRead_eq_fast_normalizedResidual hp ((b i).curry h) ((θ i).curry h)
      (J i) ((V i).curry h) (γ i) (β h i) (P h i) (hInv h (hdom h hh) i x hx)
      (hP h (hdom h hh) i x hx) hh.1.ne' hσe
  have hCompat (i j : ι) : f i =ᵐ[(volume : Measure E).restrict ((A h).overlap i j)] f j := by
    filter_upwards [hOverlap h (hdom h hh) i j, ae_restrict_mem ((A h).overlap i j).isOpen.measurableSet] with x hx hz
    exact ((he i ((A h).overlap_le_left i j hz)).symm.trans hx).trans
      (he j ((A h).overlap_le_right i j hz))
  obtain ⟨err,herr,hErrB⟩ := scaledForcingGraph_of_compatibleReads (A h) (hL h)
    (hfinite h (hdom h hh)) 2 h hh.1 f hf hCompat (fun i => (hjet h hh i).1)
    (mul_nonneg hB (pow_nonneg hh.1.le _)) (hμ h (hdom h hh))
    (fun i n hn x hx => (hjet h hh i).2 n hn x hx)
  refine ⟨err,fun i => (herr i).trans ?_,?_⟩
  · filter_upwards [ae_restrict_mem (Ω h i).isOpen.measurableSet] with x hx
    exact (he i hx).symm
  · have hnorm : B * h^(N+1) / h = B * h^N := by
      rw [pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hh.1.ne']
    simpa only [C, Nat.reduceAdd, Nat.cast_ofNat, hnorm, mul_assoc] using hErrB

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_parametric_pzero_forcingOnAtlas
