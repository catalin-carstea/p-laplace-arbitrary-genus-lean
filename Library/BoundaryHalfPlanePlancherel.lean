import BoundaryHalfPlaneSymbol
import FieldMap
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set Filter

noncomputable section

namespace PLaplaceGenus

/-- The unitary change of frequency variable `ξ = s ν` on spectral amplitudes. -/
def scaledFrequency (s : ℝ) (g : ℝ → ℂ) (ν : ℝ) : ℂ :=
  (Real.sqrt s : ℂ) * g (s * ν)

theorem scaledFrequency_norm_sq {s : ℝ} (hs : 0 ≤ s) (g : ℝ → ℂ) (ν : ℝ) :
    ‖scaledFrequency s g ν‖ ^ (2 : ℕ) = s * ‖g (s * ν)‖ ^ (2 : ℕ) := by
  rw [scaledFrequency, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt hs]

theorem memLp_scaledFrequency {s : ℝ} (hs : 0 < s) {g : ℝ → ℂ}
    (hg : Measurable g) (hL : MemLp g 2 volume) : MemLp (scaledFrequency s g) 2 volume := by
  have hmeas : Measurable (scaledFrequency s g) :=
    (hg.comp (measurable_const.mul measurable_id)).const_mul _
  apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2
  simp_rw [scaledFrequency_norm_sq hs.le]
  exact (integrable_comp_mul_left_iff (fun ξ => ‖g ξ‖ ^ (2 : ℕ)) hs.ne').2
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hL) |>.const_mul s

/-- Mathlib uses the phase `2π S ν`. With `ξ = 2π ν`, its inverse on the
scaled amplitude is the unitary angular-frequency inverse. -/
def angularFourierInverse (g : ℝ → ℂ) (hg : Measurable g) (hL : MemLp g 2 volume) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm
    ((memLp_scaledFrequency (by positivity : 0 < 2 * Real.pi) hg hL).toLp
      (scaledFrequency (2 * Real.pi) g))

/-- Plancherel with Lebesgue measure in angular frequency. -/
theorem norm_angularFourierInverse_sq (g : ℝ → ℂ)
    (hg : Measurable g) (hL : MemLp g 2 volume) :
    ‖angularFourierInverse g hg hL‖ ^ (2 : ℕ) = ∫ ξ, ‖g ξ‖ ^ (2 : ℕ) := by
  let s : ℝ := 2 * Real.pi
  have hs : 0 < s := by dsimp [s]; positivity
  let h := memLp_scaledFrequency hs hg hL
  change ‖(Lp.fourierTransformₗᵢ ℝ ℂ).symm (h.toLp (scaledFrequency s g))‖ ^ (2 : ℕ) = _
  rw [LinearIsometryEquiv.norm_map]
  have hnorm : ‖h.toLp (scaledFrequency s g)‖ ^ (2 : ℕ) =
      ∫ ν : ℝ, ‖h.toLp (scaledFrequency s g) ν‖ ^ (2 : ℕ) := by
    simp only [← Real.rpow_natCast]
    simpa only [ENNReal.toReal_ofNat, Nat.cast_ofNat] using
      (norm_Lp_rpow_eq_integral (h.toLp (scaledFrequency s g))
        (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤))
  rw [hnorm]
  calc
    _ = ∫ ν : ℝ, ‖scaledFrequency s g ν‖ ^ (2 : ℕ) := by
      apply integral_congr_ae
      filter_upwards [h.coeFn_toLp] with ν hν
      rw [hν]
    _ = s * ∫ ν : ℝ, (fun ξ => ‖g ξ‖ ^ (2 : ℕ)) (s * ν) := by
      simp_rw [scaledFrequency_norm_sq hs.le, integral_const_mul]
    _ = ∫ ξ, ‖g ξ‖ ^ (2 : ℕ) := by
      rw [Measure.integral_comp_mul_left (fun ξ : ℝ => ‖g ξ‖ ^ (2 : ℕ)) s, abs_of_nonneg (inv_nonneg.2 hs.le), smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

/-- The two Fourier multipliers after completing the square in the matrix
energy, in tangent-first order. -/
def halfPlaneEnergyWeight (a b c ξ : ℝ) (tangent : Bool) : ℂ :=
  let d := halfPlaneDetFactor a b c / Real.sqrt c
  if tangent then (d : ℂ) * (Complex.I * (ξ : ℂ)) else (-d * |ξ| : ℝ)

theorem halfPlaneEnergyWeight_tangent (a b c ξ : ℝ) :
    halfPlaneEnergyWeight a b c ξ true =
      (halfPlaneDetFactor a b c / Real.sqrt c : ℝ) * (halfPlaneGradientSymbol a b c ξ).1 := rfl

theorem halfPlaneEnergyWeight_normal {a b c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    halfPlaneEnergyWeight a b c ξ false =
      (Real.sqrt c : ℂ) * ((halfPlaneGradientSymbol a b c ξ).2 +
        ((b / c : ℝ) : ℂ) * (halfPlaneGradientSymbol a b c ξ).1) := by
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hsC : (Real.sqrt c : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hc).ne'
  have hsq : (Real.sqrt c : ℂ) ^ 2 = (c : ℂ) := by
    exact_mod_cast Real.sq_sqrt hc.le
  simp only [halfPlaneEnergyWeight, Bool.false_eq_true, ite_false, halfPlaneGradientSymbol,
    halfPlaneDecay]
  push_cast
  field_simp
  linear_combination (halfPlaneDetFactor a b c : ℂ) * (|ξ| : ℝ) * hsq

theorem halfPlaneEnergyWeight_norm_sq {a b c : ℝ} (hc : 0 < c) (ξ : ℝ)
    (tangent : Bool) :
    ‖halfPlaneEnergyWeight a b c ξ tangent‖ ^ (2 : ℕ) =
      halfPlaneDetFactor a b c ^ (2 : ℕ) / c * ξ ^ (2 : ℕ) := by
  cases tangent
  · simp [halfPlaneEnergyWeight, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      div_pow, Real.sq_sqrt hc.le]
  · simp [halfPlaneEnergyWeight, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      mul_pow, div_pow, Real.sq_sqrt hc.le]

/-- A weighted Fourier slice at positive height, after completing the square. -/
def halfPlaneEnergySlice (a b c : ℝ) (g : ℝ → ℂ) (tangent : Bool) (T ξ : ℝ) : ℂ :=
  halfPlaneEnergyWeight a b c ξ tangent * halfPlaneMode a b c ξ (g ξ) T

theorem measurable_halfPlaneEnergySlice (a b c : ℝ) {g : ℝ → ℂ}
    (hg : Measurable g) (tangent : Bool) (T : ℝ) :
    Measurable (halfPlaneEnergySlice a b c g tangent T) := by
  have hlam : Measurable (halfPlaneDecay a b c) := by
    unfold halfPlaneDecay
    fun_prop
  have hmode : Measurable (fun ξ : ℝ => halfPlaneMode a b c ξ (g ξ) T) := by
    unfold halfPlaneMode
    exact (Complex.continuous_exp.measurable.comp (hlam.neg.mul_const _)).mul hg
  have hweight : Measurable (fun ξ : ℝ => halfPlaneEnergyWeight a b c ξ tangent) := by
    cases tangent <;> simp only [halfPlaneEnergyWeight, Bool.false_eq_true, ite_false, ite_true] <;>
      fun_prop
  exact hweight.mul hmode

theorem memLp_halfPlaneEnergySlice {a b c : ℝ} (hc : 0 < c) (hd : 0 < a * c - b ^ 2)
    {g : ℝ → ℂ} (hg : Measurable g)
    (hfin : Integrable (fun ξ => |ξ| * ‖g ξ‖ ^ (2 : ℕ)) volume)
    (tangent : Bool) {T : ℝ} (hT : 0 < T) :
    MemLp (halfPlaneEnergySlice a b c g tangent T) 2 volume := by
  let d := halfPlaneDetFactor a b c
  let k := 2 * (d / c) * T
  have hd' : 0 < d := Real.sqrt_pos.2 hd
  have hk : 0 < k := by dsimp [k]; positivity
  have hm := measurable_halfPlaneEnergySlice a b c hg tangent T
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
  refine (hfin.const_mul (d ^ 2 / c / k)).mono' (hm.norm.pow_const _).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro ξ
  have hdec : (-2 * (halfPlaneDecay a b c ξ).re) * T = -(k * |ξ|) := by
    rw [halfPlaneDecay_re]
    dsimp [d, k]
    ring
  have hbound : |ξ| * Real.exp (-(k * |ξ|)) ≤ 1 / k := by
    have h := Real.add_one_le_exp (k * |ξ|)
    have h' : k * |ξ| ≤ Real.exp (k * |ξ|) := by linarith
    have h'' : k * |ξ| * Real.exp (-(k * |ξ|)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact h'
    apply (le_div_iff₀ hk).2
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h''
  rw [Real.norm_of_nonneg (sq_nonneg _), halfPlaneEnergySlice, norm_mul, mul_pow,
    halfPlaneEnergyWeight_norm_sq hc, halfPlaneMode_norm_sq, hdec]
  dsimp [d]
  calc
    _ = halfPlaneDetFactor a b c ^ 2 / c * (|ξ| * ‖g ξ‖ ^ 2) *
          (|ξ| * Real.exp (-(k * |ξ|))) := by rw [← sq_abs ξ]; ring
    _ ≤ _ := by
      have hcoef : 0 ≤ halfPlaneDetFactor a b c ^ 2 / c * (|ξ| * ‖g ξ‖ ^ 2) := by
        positivity
      simpa only [div_eq_mul_inv, one_mul, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hbound hcoef

/-- The physical L² slice obtained from a spectral energy slice. -/
def halfPlanePhysicalEnergySlice {a b c : ℝ} (hc : 0 < c) (hd : 0 < a * c - b ^ 2)
    (g : ℝ → ℂ) (hg : Measurable g)
    (hfin : Integrable (fun ξ => |ξ| * ‖g ξ‖ ^ (2 : ℕ)) volume)
    (tangent : Bool) (T : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  if hT : 0 < T then
    angularFourierInverse (halfPlaneEnergySlice a b c g tangent T)
      (measurable_halfPlaneEnergySlice a b c hg tangent T)
      (memLp_halfPlaneEnergySlice hc hd hg hfin tangent hT)
  else 0

theorem halfPlanePhysicalEnergySlice_sum_sq {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) (g : ℝ → ℂ) (hg : Measurable g)
    (hfin : Integrable (fun ξ => |ξ| * ‖g ξ‖ ^ (2 : ℕ)) volume)
    {T : ℝ} (hT : 0 < T) :
    ‖halfPlanePhysicalEnergySlice hc hd g hg hfin true T‖ ^ (2 : ℕ) +
      ‖halfPlanePhysicalEnergySlice hc hd g hg hfin false T‖ ^ (2 : ℕ) =
      ∫ ξ, halfPlaneEnergySymbol a b c ξ * ‖halfPlaneMode a b c ξ (g ξ) T‖ ^ (2 : ℕ) := by
  simp only [halfPlanePhysicalEnergySlice, dite_eq_left hT, norm_angularFourierInverse_sq]
  rw [← integral_add
    ((memLp_two_iff_integrable_sq_norm
      (measurable_halfPlaneEnergySlice a b c hg true T).aestronglyMeasurable).1
      (memLp_halfPlaneEnergySlice hc hd hg hfin true hT))
    ((memLp_two_iff_integrable_sq_norm
      (measurable_halfPlaneEnergySlice a b c hg false T).aestronglyMeasurable).1
      (memLp_halfPlaneEnergySlice hc hd hg hfin false hT))]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    simp only [halfPlaneEnergySlice, norm_mul, mul_pow, halfPlaneEnergyWeight_norm_sq hc,
      halfPlaneEnergySymbol_eq a b c ξ hc.ne' hd.le]
    ring

/-- Plancherel on the two completed-square components and Fubini over the
half-line produce the determinant-weighted boundary energy. -/
theorem halfPlane_physicalL2Energy_integral {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) (g : ℝ → ℂ) (hg : Measurable g)
    (hfin : Integrable (fun ξ => |ξ| * ‖g ξ‖ ^ (2 : ℕ)) volume) :
    let E := fun T => ‖halfPlanePhysicalEnergySlice hc hd g hg hfin true T‖ ^ (2 : ℕ) +
      ‖halfPlanePhysicalEnergySlice hc hd g hg hfin false T‖ ^ (2 : ℕ)
    IntegrableOn E (Ioi 0) ∧
      (∫ T in Ioi 0, E T) =
        halfPlaneDetFactor a b c * ∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ) := by
  intro E
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let f : ℝ × ℝ → ℝ := fun q =>
    halfPlaneEnergySymbol a b c q.1 * ‖halfPlaneMode a b c q.1 (g q.1) q.2‖ ^ (2 : ℕ)
  obtain ⟨hf, hI⟩ := halfPlane_fourier_energy_integral hc hd g hg hfin
  change Integrable f (volume.prod ν) at hf
  change (∫ q, f q ∂volume.prod ν) = _ at hI
  have hE : E =ᵐ[ν] fun T => ∫ ξ, f (ξ, T) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    exact halfPlanePhysicalEnergySlice_sum_sq hc hd g hg hfin hT
  refine ⟨hf.swap.integral_prod_left.congr hE.symm, ?_⟩
  change (∫ T, E T ∂ν) = _
  rw [integral_congr_ae hE, ← integral_prod_symm f hf]
  exact hI

end PLaplaceGenus

#print axioms PLaplaceGenus.norm_angularFourierInverse_sq

#print axioms PLaplaceGenus.halfPlaneEnergyWeight_normal
#print axioms PLaplaceGenus.halfPlane_physicalL2Energy_integral
