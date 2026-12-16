import WolffAffineWkpUndilation
import WolffBoundedOverlapWkp
import WolffSemiclassicalWkpNormBounds
import WolffNonlinearCoverSum

noncomputable section

set_option maxHeartbeats 450000
open Set Filter Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal BigOperators Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

open Classical in
/-- Finite physical chart cover with exact affine descriptions of the local domains. -/
structure WolffAffineRemainderCover (Ω : Opens E) (h : ℝ) (ι : Type*) [Fintype ι] where
  phys : ι → Opens E
  rescaled : ι → Opens E
  center : ι → E
  covers : (⨆ i, phys i) = Ω
  image : ∀ i, affineDilation (center i) h '' (rescaled i : Set E) = phys i
  overlap : ℕ
  multiplicity : ∀ᵐ x ∂(volume : Measure E).restrict Ω,
    (Finset.univ.filter (fun i => x ∈ phys i)).card ≤ overlap

theorem WolffAffineRemainderCover.phys_le {Ω : Opens E} {h : ℝ}
    {ι : Type*} [Fintype ι] (Q : WolffAffineRemainderCover Ω h ι) (i : ι) : Q.phys i ≤ Ω := by
  exact (le_iSup Q.phys i).trans (le_of_eq Q.covers)

/-- The two-dimensional normalized semiclassical weak-graph norm. -/
def normalizedChartNorm {Ω : Opens E} (h : ℝ) (k : ℕ) (v : AffineSobolevSpace Ω k) : ℝ :=
  h⁻¹ * Real.sqrt (semiclassicalWkpNormSq h k v)

theorem normalizedChartNorm_nonneg {Ω : Opens E} {h : ℝ} (hh : 0 < h) (k : ℕ)
    (v : AffineSobolevSpace Ω k) : 0 ≤ normalizedChartNorm h k v :=
  mul_nonneg (inv_nonneg.mpr hh.le) (Real.sqrt_nonneg _)

private theorem normalizedChartNorm_sq {Ω : Opens E} (h : ℝ) (k : ℕ)
    (v : AffineSobolevSpace Ω k) :
    normalizedChartNorm h k v ^ 2 = h⁻¹ ^ 2 * semiclassicalWkpNormSq h k v := by
  rw [normalizedChartNorm, mul_pow, Real.sq_sqrt (semiclassicalWkpNormSq_nonneg h k v)]

theorem AffineWkpRead.normalizedChartNorm
    {U V : Opens E} (x₀ : E) (h : ℝ) (hh : 0 < h)
    (hImage : affineDilation x₀ h '' (U : Set E) = (V : Set E))
    {k : ℕ} {u : AffineSobolevSpace V k} {v : AffineSobolevSpace U k}
    (hRead : AffineWkpRead (affineDilation x₀ h) h k u v) :
    normalizedChartNorm h k u = ‖v‖ := by
  rw [PLaplaceGenus.Wolff.normalizedChartNorm, hRead.semiclassicalNorm x₀ h hh hImage, ← mul_assoc,
    inv_mul_cancel₀ hh.ne', one_mul]

theorem eventuallyEq_of_affineDilation_image
    {U V : Opens E} (q : E) (h : ℝ) (hh : 0 < h)
    (hImage : affineDilation q h '' (U : Set E) = V)
    {F : Type*} {f g : E → F}
    (he : (f ∘ affineDilation q h) =ᵐ[(volume : Measure E).restrict U]
      g ∘ affineDilation q h) : f =ᵐ[(volume : Measure E).restrict V] g := by
  let T := affineDilation q h
  let J := affineDilation (-(h⁻¹ • q)) h⁻¹
  have hJ (x : E) : J x = affineUndilation q h x := by
    change -(h⁻¹ • q) + h⁻¹ • x = h⁻¹ • (x - q)
    rw [smul_sub, sub_eq_add_neg, add_comm]
  have hJT : LeftInverse J T := fun x => (hJ (T x)).trans (affineUndilation_leftInverse q hh.ne' x)
  have hTJ : RightInverse J T := fun x => by
    rw [hJ]
    exact affineUndilation_rightInverse q hh.ne' x
  have hImg : J '' (V : Set E) = U := by
    rw [← hImage, ← image_comp]
    change (J ∘ T) '' (U : Set E) = U
    rw [show J ∘ T = id from funext hJT, image_id]
  let m := ENNReal.ofReal (h⁻¹ ^ 2)
  have hm : m ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (inv_ne_zero hh.ne'))).ne'
  have hMap : Measure.map J (m • (volume : Measure E).restrict V) = volume.restrict U := by
    rw [affineDilation_volume_image (-(h⁻¹ • q)) h⁻¹ (inv_ne_zero hh.ne')
      _ V.isOpen.measurableSet, hImg]
  rw [← hMap] at he
  have h := ae_of_ae_map
    (contDiff_affineDilation (-(h⁻¹ • q)) h⁻¹).continuous.measurable.aemeasurable he
  filter_upwards [(Measure.ae_ennreal_smul_measure_iff hm).mp h] with x hx
  change f (T (J x)) = g (T (J x)) at hx
  rwa [hTJ x] at hx

private theorem eq_affineWkpRead_sub
    {U V : Opens E} {T : E → E} {h : ℝ} {k : ℕ}
    {u v : AffineSobolevSpace V k} {R S D : AffineSobolevSpace U k}
    (hr : AffineWkpRead T h k u R) (hs : AffineWkpRead T h k v S)
    (hd : AffineWkpRead T h k (u - v) D)
    (hcomp : ∀ {f g : E → ℝ}, f =ᵐ[(volume : Measure E).restrict V] g →
      f ∘ T =ᵐ[(volume : Measure E).restrict U] g ∘ T) :
    R - S = D := by
  apply Wkp.ext k
  apply Lp.ext
  have hv : (Wkp.value k (u - v) : E → ℝ) =ᵐ[(volume : Measure E).restrict V]
      fun x => Wkp.value k u x - Wkp.value k v x := by
    rw [Wkp.value_sub k]
    exact Lp.coeFn_sub _ _
  rw [Wkp.value_sub k]
  filter_upwards [Lp.coeFn_sub (Wkp.value k R) (Wkp.value k S), hr.value, hs.value, hd.value,
    hcomp hv] with x hx hR hS hD huv
  simp only [hx, Pi.sub_apply, hR, hS, hD, Function.comp_apply] at *
  exact huv.symm

theorem eventuallyEq_comp_affineDilation_cover
    {U V : Opens E} (q : E) (h : ℝ) (hh : h ≠ 0)
    (hImage : affineDilation q h '' (U : Set E) = (V : Set E))
    {f g : E → ℝ} (hfg : f =ᵐ[(volume : Measure E).restrict V] g) :
    f ∘ affineDilation q h =ᵐ[(volume : Measure E).restrict U] g ∘ affineDilation q h := by
  let m := ENNReal.ofReal (h ^ 2)
  have hm : m ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hh)).ne'
  have heq : Measure.map (affineDilation q h) (m • (volume : Measure E).restrict U) =
      (volume : Measure E).restrict V := by
    rw [affineDilation_volume_image q h hh U U.isOpen.measurableSet, hImage]
  rw [← heq] at hfg
  exact (Measure.ae_ennreal_smul_measure_iff hm).mp (ae_of_ae_map
    (contDiff_affineDilation q h).continuous.measurable.aemeasurable hfg)

open Classical in
theorem sum_normalized_reads_sq {Ω : Opens E} {h : ℝ} (hh : 0 < h)
    {ι : Type*} [Fintype ι] (Q : WolffAffineRemainderCover Ω h ι)
    (k : ℕ) (u : AffineSobolevSpace Ω k)
    (v : ∀ i, AffineSobolevSpace (Q.rescaled i) k)
    (hv : ∀ i, AffineWkpRead (affineDilation (Q.center i) h) h k
      (Wkp.restrictL (Q.phys_le i) k u) (v i)) :
    ∑ i, ‖v i‖ ^ 2 ≤ (Q.overlap : ℝ) * normalizedChartNorm h k u ^ 2 := by
  have hU (i : ι) : Q.phys i ≤ Ω := Q.phys_le i
  have heq (i : ι) : ‖v i‖ ^ 2 =
      h⁻¹ ^ 2 * semiclassicalWkpNormSq h k (Wkp.restrictL (hU i) k u) := by
    rw [← (hv i).normalizedChartNorm (Q.center i) h hh (Q.image i), normalizedChartNorm_sq]
  have hsum := sum_semiclassicalWkpNormSq_restrictL_le_of_card_le Q.phys hU
    Q.overlap Q.multiplicity h k u
  simp only [heq, ← Finset.mul_sum, normalizedChartNorm_sq]
  rw [mul_left_comm (Q.overlap : ℝ)]
  exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

private theorem norm_le_sqrt_overlap_normalized {Ω : Opens E} {h : ℝ} (hh : 0 < h)
    {ι : Type*} [Fintype ι] (Q : WolffAffineRemainderCover Ω h ι)
    (k : ℕ) (u : AffineSobolevSpace Ω k) (v : ∀ i, AffineSobolevSpace (Q.rescaled i) k)
    (hv : ∀ i, AffineWkpRead (affineDilation (Q.center i) h) h k
      (Wkp.restrictL (Q.phys_le i) k u) (v i)) (i : ι) :
    ‖v i‖ ≤ Real.sqrt (Q.overlap : ℝ) * normalizedChartNorm h k u := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (normalizedChartNorm_nonneg hh k u))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)).trans
    (sum_normalized_reads_sq hh Q k u v hv)

/-- A common residual readout on an affine bounded-overlap cover determines
the canonical global weak graph. The local perturbation difference remains
in the square-summable factor. -/
theorem exists_normalized_global_remainder_on_affine_cover
    {ι : Type*} [Fintype ι] {Ω : Opens E} {h : ℝ} (hh : 0 < h)
    (Q : WolffAffineRemainderCover Ω h ι) {k l : ℕ}
    (r s : AffineSobolevSpace Ω k) {δ C : ℝ} (hC : 0 ≤ C)
    (hrsmall : Real.sqrt (Q.overlap : ℝ) * normalizedChartNorm h k r ≤ δ)
    (hssmall : Real.sqrt (Q.overlap : ℝ) * normalizedChartNorm h k s ≤ δ)
    (F : E → ℝ)
    (hlocal : ∀ i (R S : AffineSobolevSpace (Q.rescaled i) k),
      AffineWkpRead (affineDilation (Q.center i) h) h k
        (Wkp.restrictL (Q.phys_le i) k r) R →
      AffineWkpRead (affineDilation (Q.center i) h) h k
        (Wkp.restrictL (Q.phys_le i) k s) S →
      ‖R‖ ≤ δ → ‖S‖ ≤ δ →
      ∃ V : AffineSobolevSpace (Q.rescaled i) l,
        (Wkp.value l V : E → ℝ) =ᵐ[(volume : Measure E).restrict (Q.rescaled i)]
          F ∘ affineDilation (Q.center i) h ∧
          ‖V‖ ≤ C * (‖R‖ + ‖S‖) * ‖R - S‖) :
    ∃ v : AffineSobolevSpace Ω l, (Wkp.value l v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] F ∧
      normalizedChartNorm h l v ≤ (Q.overlap : ℝ) * C *
        (normalizedChartNorm h k r + normalizedChartNorm h k s) * normalizedChartNorm h k (r - s) := by
  classical
  let hU (i : ι) : Q.phys i ≤ Ω := Q.phys_le i
  have hRead (u : AffineSobolevSpace Ω k) (i : ι) :=
    exists_affineWkpRead (Q.center i) h hh.ne' (Q.image i) k (Wkp.restrictL (hU i) k u)
  choose R hR using hRead r
  choose S hS using hRead s
  choose D hD using hRead (r - s)
  have hd (i : ι) : R i - S i = D i := by
    apply eq_affineWkpRead_sub (hR i) (hS i)
    · rw [← map_sub]
      exact hD i
    · exact eventuallyEq_comp_affineDilation_cover (Q.center i) h hh.ne' (Q.image i)
  have hOut (i : ι) := hlocal i (R i) (S i) (hR i) (hS i)
    ((norm_le_sqrt_overlap_normalized hh Q k r R hR i).trans hrsmall)
    ((norm_le_sqrt_overlap_normalized hh Q k s S hS i).trans hssmall)
  choose V hV hVN using hOut
  have hPhysical (i : ι) := exists_affineUndilationWkp_semiclassicalNormSq
    (Q.center i) h hh (Q.image i) l (V i)
  choose P _ hP hPN using hPhysical
  have hPV (i : ι) : (Wkp.value l (P i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Q.phys i)] F :=
    eventuallyEq_of_affineDilation_image (Q.center i) h hh (Q.image i)
      ((hP i).value.symm.trans (hV i))
  obtain ⟨v, hv, hnorm⟩ := exists_Wkp_of_finiteCover_semiclassical Q.phys Q.covers h l P hPV
  refine ⟨v, hv, ?_⟩
  let K := Real.sqrt (Q.overlap : ℝ)
  let a := normalizedChartNorm h k r
  let b := normalizedChartNorm h k s
  let d := normalizedChartNorm h k (r - s)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hK₂ : K ^ 2 = (Q.overlap : ℝ) := Real.sq_sqrt (by positivity)
  have hsqr (x : ℝ) : K ^ 2 * x ^ 2 = (K * x) ^ 2 := (mul_pow _ _ _).symm
  have hsumR : ∑ i, ‖R i‖ ^ 2 ≤ (K * a) ^ 2 := by
    rw [← hsqr, hK₂]
    exact sum_normalized_reads_sq hh Q k r R hR
  have hsumS : ∑ i, ‖S i‖ ^ 2 ≤ (K * b) ^ 2 := by
    rw [← hsqr, hK₂]
    exact sum_normalized_reads_sq hh Q k s S hS
  have hsumD : ∑ i, ‖D i‖ ^ 2 ≤ (K * d) ^ 2 := by
    rw [← hsqr, hK₂]
    exact sum_normalized_reads_sq hh Q k (r - s) D hD
  have hhOut := sum_sq_le_of_local_nonlinear_bound Finset.univ
    (fun i => ‖R i‖) (fun i => ‖S i‖) (fun i => ‖D i‖) (fun i => ‖V i‖)
    (mul_nonneg hK (normalizedChartNorm_nonneg hh k r))
    (mul_nonneg hK (normalizedChartNorm_nonneg hh k s))
    hC (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) hsumR hsumS hsumD
    (fun i _ => by simpa only [hd i] using hVN i)
  have hnorm' : semiclassicalWkpNormSq h l v ≤ h ^ 2 * ∑ i, ‖V i‖ ^ 2 := by
    simpa only [hPN, Finset.mul_sum] using hnorm
  have hnorm'' : normalizedChartNorm h l v ^ 2 ≤ ∑ i, ‖V i‖ ^ 2 := by
    rw [normalizedChartNorm_sq]
    apply (mul_le_mul_of_nonneg_left hnorm' (sq_nonneg h⁻¹)).trans
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hh.ne', one_pow, one_mul]
  have ha : 0 ≤ a := normalizedChartNorm_nonneg hh k r
  have hb : 0 ≤ b := normalizedChartNorm_nonneg hh k s
  have hd₀ : 0 ≤ d := normalizedChartNorm_nonneg hh k (r - s)
  refine (sq_le_sq₀ (normalizedChartNorm_nonneg hh l v)
    (by positivity)).mp (hnorm''.trans ?_)
  calc
    ∑ i, ‖V i‖ ^ 2 ≤ C ^ 2 * (K * a + K * b) ^ 2 * (K * d) ^ 2 := hhOut
    _ = ((Q.overlap : ℝ) * C * (a + b) * d) ^ 2 := by
      rw [← hK₂]
      ring

#print axioms exists_normalized_global_remainder_on_affine_cover
end PLaplaceGenus.Wolff
