import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology BigOperators

namespace PLaplaceGenus

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [MeasurableSpace X] [BorelSpace X]

local notation "Test" => C^∞⟮I, X; 𝓘(ℝ), ℝ⟯

omit [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem continuous_mul_of_tsupport_inside
    {U : Set X} (hU : IsOpen U) {k f : X → ℝ} (hk : Continuous k)
    (hks : tsupport k ⊆ U) (hf : ContinuousOn f U) :
    Continuous (fun x => k x * f x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact hk.continuousAt.mul (hf.continuousAt (hU.mem_nhds hx))
  · have hcl : IsClosed (tsupport k) := isClosed_closure
    have hz : (tsupport k)ᶜ ∈ 𝓝 x := hcl.isOpen_compl.mem_nhds (fun h => hx (hks h))
    apply (continuousAt_const (x := x) (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hz] with z hz'
    simp only [image_eq_zero_of_notMem_tsupport hz', zero_mul]

private theorem leOn_of_local_current_pairings
    (μ : Measure X) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {U : Set X} (hU : IsOpen U) {f g : X → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ k : Test, tsupport k ⊆ U →
      (∫ x in U, k x * f x ∂μ) = ∫ x in U, k x * g x ∂μ) :
    ∀ x ∈ U, f x ≤ g x := by
  intro x hx
  by_contra! hn
  let W := U ∩ (f - g) ⁻¹' Ioi (0 : ℝ)
  have hW : IsOpen W := (hf.sub hg).isOpen_inter_preimage hU isOpen_Ioi
  have hxW : x ∈ W := ⟨hx, sub_pos.2 hn⟩
  have hWn : W ∈ 𝓝ˢ ({x} : Set X) := by simpa using hW.mem_nhds hxW
  obtain ⟨V, hV, hxV, hVW⟩ := (isCompact_singleton (x := x)).exists_isOpen_closure_subset hWn
  have hDis : Disjoint Vᶜ ({x} : Set X) :=
    disjoint_left.mpr (fun y hy hy' => hy (hxV hy'))
  obtain ⟨k, hk0, hk1, hkI⟩ := exists_contMDiffMap_zero_one_of_isClosed I
    hV.isClosed_compl isClosed_singleton hDis (n := ⊤)
  have hkW : tsupport k ⊆ W := (closure_mono (fun z hz => by
    by_contra hzV
    exact hz (hk0 hzV))).trans hVW
  have hkU : tsupport k ⊆ U := hkW.trans inter_subset_left
  have hK0 (z : X) (hz : z ∉ U) : k z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hmem => hz (hkU hmem))
  have hfC := continuous_mul_of_tsupport_inside hU (ContMDiffMap.contMDiff k).continuous hkU hf
  have hgC := continuous_mul_of_tsupport_inside hU (ContMDiffMap.contMDiff k).continuous hkU hg
  have hfI : Integrable (fun z => k z * f z) μ :=
    hfC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgI : Integrable (fun z => k z * g z) μ :=
    hgC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let d := fun z => k z * f z - k z * g z
  have hdC : Continuous d := hfC.sub hgC
  have hdI : Integrable d μ := hfI.sub hgI
  have hd0 : 0 ≤ d := by
    intro z
    change 0 ≤ k z * f z - k z * g z
    rw [← mul_sub]
    by_cases hz : z ∈ W
    · exact mul_nonneg (hkI z).1 (show 0 < f z - g z from hz.2).le
    · rw [image_eq_zero_of_notMem_tsupport (fun hmem => hz (hkW hmem)), zero_mul]
  have hdx : d x ≠ 0 := by
    change k x * f x - k x * g x ≠ 0
    have hkx : k x = 1 := hk1 (mem_singleton x)
    simp [hkx, sub_ne_zero.mpr hn.ne']
  have hpos := integral_pos_of_integrable_nonneg_ne_zero hdC hdI hd0 hdx
  have hfg := h k hkU
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hK0 z hz, zero_mul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hK0 z hz, zero_mul])] at hfg
  change 0 < ∫ z, k z * f z - k z * g z ∂μ at hpos
  rw [integral_sub hfI hgI, hfg, sub_self] at hpos
  exact (lt_irrefl _ hpos)

omit [T2Space X] [CompactSpace X] [BorelSpace X] in
private theorem integral_eq_of_current_eqOn
    (μ : Measure X) {U : Set X} {k f g : X → ℝ}
    (hks : tsupport k ⊆ U) (he : EqOn f g U) :
    (∫ x in U, k x * f x ∂μ) = ∫ x, k x * g x ∂μ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (hks hx')), zero_mul])]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change k x * f x = k x * g x
  by_cases hx : x ∈ U
  · rw [he hx]
  · rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (hks hx')), zero_mul, zero_mul]

set_option maxHeartbeats 3000000 in
/-- Local continuous currents for the same functional on smooth tests
identify a continuous global current relative to the fixed positive
boundary measure. The smooth partition is subordinate to the very
same finite family of open windows on which the local tests are valid. -/
theorem exists_continuousCurrent_of_local_pairings
    (μ : Measure X) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {ι : Type*} [Fintype ι] (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hCover : (univ : Set X) ⊆ ⋃ i, U i) (L : Test →ₗ[ℝ] ℝ)
    (F : ι → X → ℝ) (hF : ∀ i, ContinuousOn (F i) (U i))
    (hPair : ∀ i (k : Test), tsupport k ⊆ U i →
      L k = ∫ x in U i, k x * F i x ∂μ) :
    ∃ J : X → ℝ, Continuous J ∧ (∀ i, EqOn J (F i) (U i)) ∧
      ∀ k : Test, L k = ∫ x, k x * J x ∂μ := by
  classical
  have hOverlap (i j : ι) : EqOn (F i) (F j) (U i ∩ U j) := by
    have hI : IsOpen (U i ∩ U j) := (hU i).inter (hU j)
    have hTests (k : Test) (hks : tsupport k ⊆ U i ∩ U j) :
        (∫ x in U i ∩ U j, k x * F i x ∂μ) = ∫ x in U i ∩ U j, k x * F j x ∂μ := by
      have hwhole (V : Set X) (hV : tsupport k ⊆ V) (l : ι) :
          (∫ x in V, k x * F l x ∂μ) = ∫ x, k x * F l x ∂μ :=
        integral_eq_of_current_eqOn μ hV (fun _ _ => rfl)
      rw [hwhole _ hks i, hwhole _ hks j,
        ← hwhole _ (hks.trans inter_subset_left) i,
        ← hwhole _ (hks.trans inter_subset_right) j,
        ← hPair i k (hks.trans inter_subset_left),
        ← hPair j k (hks.trans inter_subset_right)]
    exact fun x hx => le_antisymm
      (leOn_of_local_current_pairings μ hI ((hF i).mono inter_subset_left)
        ((hF j).mono inter_subset_right) hTests x hx)
      (leOn_of_local_current_pairings μ hI ((hF j).mono inter_subset_right)
        ((hF i).mono inter_subset_left) (fun k hk => (hTests k hk).symm) x hx)
  have hChoose (x : X) : ∃ i, x ∈ U i := mem_iUnion.mp (hCover (mem_univ x))
  let J (x : X) : ℝ := F (hChoose x).choose x
  have hRead (i : ι) : EqOn J (F i) (U i) := fun x hx =>
    hOverlap (hChoose x).choose i ⟨(hChoose x).choose_spec, hx⟩
  have hJC : Continuous J := continuous_of_cover_nhds (fun x => by
    obtain ⟨i, hi⟩ := hChoose x
    exact ⟨i, (hU i).mem_nhds hi⟩) (fun i => (hF i).congr (hRead i))
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU hCover
  refine ⟨J, hJC, hRead, fun k => ?_⟩
  let k₀ (i : ι) : Test := ρ i * k
  have hs (x : X) : ∑ i, ρ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  have hp (x : X) : ∑ i, k₀ i x = k x := by
    change ∑ i, ρ i x * k x = k x
    rw [← Finset.sum_mul, hs, one_mul]
  have hksum : ∑ i, k₀ i = k := by
    ext x
    have hcoe : (⇑(∑ i, k₀ i) : X → ℝ) = ∑ i, (k₀ i : X → ℝ) :=
      map_sum (ContMDiffMap.coeFnAlgHom (𝕜 := ℝ)) k₀ Finset.univ
    rw [congrFun hcoe x, Finset.sum_apply]
    exact hp x
  have hki (i : ι) : tsupport (k₀ i) ⊆ U i :=
    tsupport_mul_subset_left.trans (hρ i)
  calc
    L k = ∑ i, L (k₀ i) := by rw [← map_sum, hksum]
    _ = ∑ i, ∫ x, k₀ i x * J x ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      exact (hPair i (k₀ i) (hki i)).trans
        (integral_eq_of_current_eqOn μ (hki i) (hRead i).symm)
    _ = ∫ x, k x * J x ∂μ := by
      rw [← integral_finsetSum (μ := μ) (f := fun (i : ι) (x : X) => k₀ i x * J x) Finset.univ (fun i _ =>
        ((ContMDiffMap.contMDiff (k₀ i)).continuous.mul hJC).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change (∑ i, k₀ i x * J x) = k x * J x
      rw [← Finset.sum_mul, hp]

/-- The weak functional determines its continuous measured current
pointwise, using the same prescribed measure on smooth tests. -/
theorem continuousCurrent_eq_of_pairings
    (μ : Measure X) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ k : Test, (∫ x, k x * f x ∂μ) = ∫ x, k x * g x ∂μ) : f = g := by
  have he (k : Test) (_ : tsupport k ⊆ (univ : Set X)) :
      (∫ x in univ, k x * f x ∂μ) = ∫ x in univ, k x * g x ∂μ := by
    simpa only [Measure.restrict_univ] using h k
  funext x
  exact le_antisymm
    (leOn_of_local_current_pairings μ isOpen_univ hf.continuousOn hg.continuousOn he x (mem_univ x))
    (leOn_of_local_current_pairings μ isOpen_univ hg.continuousOn hf.continuousOn
      (fun k hk => (he k hk).symm) x (mem_univ x))

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_continuousCurrent_of_local_pairings

#print axioms PLaplaceGenus.continuousCurrent_eq_of_pairings
