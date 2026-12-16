import Proof.WolffAdaptedCoordinateHomeomorph
import Proof.WolffEuclideanModulatedAdaptation
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

noncomputable section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "IE" => 𝓘(ℝ, E)

variable {M H Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [TopologicalSpace H]
  {I : ModelWithCorners ℝ Q H} [TopologicalSpace M] [ChartedSpace H M]

/-- Apply the modulation to the global developing coordinates, using
scalar amplitude and phase functions on the same manifold. -/
def globalModulatedDeveloping {p : ℝ} (hp : 1 < p) (h : ℝ)
    (κ : M → E) (b θ : M → ℝ) (x : M) : E :=
  WithLp.toLp 2 (adaptedCoordinates hp h (WithLp.ofLp (κ x) + h • (![b x, θ x] : Covector)))

theorem contMDiff_globalModulatedDeveloping {p : ℝ} (hp : 1 < p) (h : ℝ)
    (κ : M → E) (b θ : M → ℝ) (hκ : ContMDiff I IE ∞ κ)
    (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b) (hθ : ContMDiff I 𝓘(ℝ, ℝ) ∞ θ) :
    ContMDiff I IE ∞ (globalModulatedDeveloping hp h κ b θ) := by
  let L : E ≃L[ℝ] Covector := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  have hslow : ContMDiff I 𝓘(ℝ, Covector) ∞ (fun x => (![b x, θ x] : Covector)) := by
    apply contMDiff_pi_module_iff.mpr
    intro i
    fin_cases i
    · exact hb
    · exact hθ
  let shift (z : Covector × Covector) := z.1 + h • z.2
  have hScaled : ContDiff ℝ ∞ (fun z : Covector × Covector => h • z.2) :=
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Covector × Covector → Covector)).const_smul h
  have hShift : ContDiff ℝ ∞ shift := contDiff_fst.add hScaled
  have hNorm : ContMDiff I 𝓘(ℝ, Covector) ∞ (fun x => L (κ x) + h • ![b x, θ x]) :=
    hShift.contMDiff.comp ((L.toContinuousLinearMap.contMDiff.comp hκ).prodMk_space hslow)
  exact L.symm.toContinuousLinearMap.contMDiff.comp
    (((contDiff_adaptedCoordinates hp h).contMDiff).comp hNorm)

theorem globalModulatedDeveloping_eq_local {p : ℝ} (hp : 1 < p) (h : ℝ)
    (κ : M → E) (b θ : M → ℝ) (e : OpenPartialHomeomorph M E)
    (he : EqOn e κ e.source) (B Θ : E → ℝ)
    (hb : EqOn b (B ∘ e) e.source) (hθ : EqOn θ (Θ ∘ e) e.source) :
    EqOn (globalModulatedDeveloping hp h κ b θ)
      (euclideanModulatedAdaptation hp h B Θ ∘ e) e.source := by
  intro x hx
  rw [globalModulatedDeveloping,hb hx,hθ hx,← he hx]
  rfl

/-- The actual adapted first coordinate has a common slab bound on a
compact slow window throughout the small-wavelength interval. -/
theorem exists_globalModulatedDeveloping_slab {p : ℝ} (hp : 1 < p)
    (κ : M → E) (b θ : ℝ × M → ℝ) {K : Set M} (hK : IsCompact K)
    (hκ : ContinuousOn κ K) (hb : ContinuousOn b (Icc (0 : ℝ) 1 ×ˢ K)) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ h ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      |globalModulatedDeveloping hp h κ (b.curry h) (θ.curry h) x 0| ≤ T := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hκ))
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hb
  let d := |(p - 2) / (2 * (p - 1))|
  have hd (s : ℝ) : |Real.log (amplitude hp s)| ≤ d := by
    rw [amplitude,Real.log_exp,abs_mul,abs_of_nonneg (sq_nonneg (Real.sin (phase hp s)))]
    exact (mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  refine ⟨max 0 C + max 0 B + d,by positivity,fun h hh x hx => ?_⟩
  let t := (κ x 1 + h * θ (h,x)) / h
  have h0 : |κ x 0| ≤ max 0 C := by
    have hCX : ‖κ x 0‖ ≤ C := hC x hx
    exact (Real.norm_eq_abs (κ x 0) ▸ hCX).trans (le_max_right 0 C)
  have hslow : |b (h,x)| ≤ max 0 B := by
    simpa only [Real.norm_eq_abs] using (hB (h,x) ⟨hh,hx⟩).trans (le_max_right 0 B)
  change |κ x 0 + h * b (h,x) + h * Real.log (amplitude hp t)| ≤ _
  have hscale (v : ℝ) : |h * v| ≤ |v| := by
    rw [abs_mul,abs_of_nonneg hh.1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh.2 (abs_nonneg v)
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add h0 ((hscale _).trans hslow))) ((hscale _).trans (hd t)))

/-- A remapped sheet still gives an injective differential for the
global physical coordinates at each point of its original source. -/
theorem injective_mfderiv_of_modulatedSheet [IsManifold I ∞ M]
    (κ Φ : M → E) (hκ : ContMDiff I IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (e : OpenPartialHomeomorph M E) (he : EqOn e κ e.source)
    (F : E ≃ₜ E) (hF : ContDiff ℝ (⊤ : ℕ∞) (F : E → E))
    (hInv : ContDiff ℝ (⊤ : ℕ∞) (F.symm : E → E))
    (hΦ : EqOn (e.transHomeomorph F) Φ e.source) {x : M} (hx : x ∈ e.source) :
    Injective (mfderiv I IE Φ x) := by
  have hNear : ∀ᶠ z in 𝓝 x, z ∈ e.source := e.open_source.mem_nhds hx
  have hEq : Φ =ᶠ[𝓝 x] (F : E → E) ∘ κ := hNear.mono fun z hz => by
    rw [← hΦ hz]
    change F (e z) = F (κ z)
    rw [he hz]
  have hFd : DifferentiableAt ℝ (F : E → E) (κ x) := hF.differentiable (by simp) _
  have hId : DifferentiableAt ℝ (F.symm : E → E) (F (κ x)) := hInv.differentiable (by simp) _
  have hComp : (fderiv ℝ (F.symm : E → E) (F (κ x))).comp (fderiv ℝ (F : E → E) (κ x)) =
      ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp (κ x) hId hFd, F.symm_comp_self, fderiv_id]
  have hLeft : LeftInverse (fderiv ℝ (F.symm : E → E) (F (κ x)))
      (fderiv ℝ (F : E → E) (κ x)) :=
    fun v => DFunLike.congr_fun hComp v
  rw [hEq.mfderiv_eq (I := I) (I' := IE), mfderiv_comp x hFd.mdifferentiableAt (hκ.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  exact hLeft.injective.comp (hImm x)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.contMDiff_globalModulatedDeveloping
#print axioms PLaplaceGenus.Wolff.exists_globalModulatedDeveloping_slab
#print axioms PLaplaceGenus.Wolff.injective_mfderiv_of_modulatedSheet
