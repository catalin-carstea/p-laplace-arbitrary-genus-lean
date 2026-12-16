import Proof.WolffSymmetricPrincipalRead
import Proof.WolffSmoothFlux
import WolffIntrinsicAdaptedJacobian
import WolffIntrinsicNormalizedBackground
import SurfaceDevelopingCovector
import SurfaceDevelopingPhysicalCoefficients

noncomputable section

open Function Set Filter Matrix
open scoped ContDiff Manifold BigOperators Matrix Topology Gradient

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "HS" => (𝓡∂ 2)
local notation "IE" => (𝓘(ℝ, E))
local notation "Smooth" => (ContMDiff HS 𝓘(ℝ, ℝ) ∞)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- Smooth global principal matrix of the physical linearization, using the
same adapted derivative and scaled background as the local radial read. -/
def intrinsicPhysicalPrincipal (C h : ℝ) (J : E → E)
    (κ Φ : M → E) (u : M → ℝ) (x : M) : Mat₂ :=
  symmetricNormalizedPrincipal C J (intrinsicAdaptedJacobian κ Φ x)
    (intrinsicNormalizedBackground h κ Φ u x)

theorem intrinsicPhysicalPrincipal_symm (C h : ℝ) (J : E → E)
    (κ Φ : M → E) (u : M → ℝ) :
    ∀ i j, (fun x => intrinsicPhysicalPrincipal C h J κ Φ u x i j) =
      fun x => intrinsicPhysicalPrincipal C h J κ Φ u x j i := by
  intro i j
  funext x
  exact (congrArg (fun A : Mat₂ => A i j)
    (transpose_symmetricNormalizedPrincipal C J (intrinsicAdaptedJacobian κ Φ x)
      (intrinsicNormalizedBackground h κ Φ u x))).symm

/-- Pointwise exactness of the symmetric extension where the normalized
background exceeds the cutoff and the chart data give the actual reads. -/
theorem intrinsicPhysicalPrincipal_eq_read (p C h r : ℝ) (hr : 0 < r)
    (J : E → E) (hJ : ∀ a, r < ‖a‖ → J =ᶠ[𝓝 a] radialPFlux p)
    (κ Φ : M → E) (u : M → ℝ) {x : M} (Q : Mat₂) (a : E)
    (hQ : intrinsicAdaptedJacobian κ Φ x = Q)
    (hA : intrinsicNormalizedBackground h κ Φ u x = a) (ha : r < ‖a‖) :
    intrinsicPhysicalPrincipal C h J κ Φ u x =
      (C * Q.det)⁻¹ • (Q * euclideanJacobian (fderiv ℝ (radialPFlux p) a) * Qᵀ) := by
  rw [intrinsicPhysicalPrincipal, hQ, hA]
  exact symmetricNormalizedPrincipal_eq_radial Q (norm_pos_iff.mp (hr.trans ha)) (hJ a ha)

variable [IsManifold HS ∞ M]

private theorem intrinsicDual_smooth (κ : M → E) (hκ : ContMDiff HS IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS IE κ x)) {f : M → ℝ} (hf : Smooth f) (i : Fin 2) :
    Smooth (surfaceDevelopingDualDerivative κ i f) :=
  contMDiff_surfaceDevelopingDualDerivative κ hκ hImm hf i

private theorem intrinsicAdaptedJacobian_smooth (κ Φ : M → E) (hκ : ContMDiff HS IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS IE κ x)) (hΦ : ContMDiff HS IE ∞ Φ) :
    ∀ i j, Smooth (fun x => intrinsicAdaptedJacobian κ Φ x i j) :=
  fun i j => intrinsicDual_smooth κ hκ hImm
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp hΦ) j

private theorem intrinsicNormalizedBackground_smooth (h : ℝ) (κ Φ : M → E) (u : M → ℝ)
    (hκ : ContMDiff HS IE ∞ κ) (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (hΦ : ContMDiff HS IE ∞ Φ) (hu : Smooth u) :
    ContMDiff HS IE ∞ (intrinsicNormalizedBackground h κ Φ u) := by
  let L : E ≃L[ℝ] Covector := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  have hc : ContMDiff HS 𝓘(ℝ, Covector) ∞ (developedIntrinsicCovector κ u) :=
    contMDiff_pi_module_iff.mpr (fun i => intrinsicDual_smooth κ hκ hImm hu i)
  have hc' : ContMDiff HS IE ∞ (fun x => L.symm (developedIntrinsicCovector κ u x)) :=
    L.symm.toContinuousLinearMap.contMDiff.comp hc
  have h0 : Smooth (fun x => Φ x 0) := (EuclideanSpace.proj (𝕜 := ℝ) 0).contMDiff.comp hΦ
  have hArg : Smooth (fun x => -(Φ x 0 / h)) := by
    simp only [div_eq_mul_inv]
    exact (h0.mul (contMDiff_const (c := h⁻¹))).neg
  have hs : Smooth (fun x => h * Real.exp (-(Φ x 0 / h))) :=
    (contMDiff_const (c := h)).mul (Real.contDiff_exp.contMDiff.comp hArg)
  exact hs.smul hc'

omit [IsManifold HS ∞ M] in
private theorem smooth_matMul {A B : M → Mat₂}
    (hA : ∀ i j, Smooth (fun x => A x i j)) (hB : ∀ i j, Smooth (fun x => B x i j)) :
    ∀ i j, Smooth (fun x => (A x * B x) i j) := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

/-- The physical principal coefficients are smooth up to the boundary. -/
theorem intrinsicPhysicalPrincipal_smooth (C h : ℝ) (hC : C ≠ 0)
    (J : E → E) (hJ : ContDiff ℝ ∞ J) (κ Φ : M → E) (u : M → ℝ)
    (hκ : ContMDiff HS IE ∞ κ) (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (hΦ : ContMDiff HS IE ∞ Φ) (hu : Smooth u)
    (hQpos : ∀ x, 0 < (intrinsicAdaptedJacobian κ Φ x).det) :
    ∀ i j, Smooth (fun x => intrinsicPhysicalPrincipal C h J κ Φ u x i j) := by
  let Q := intrinsicAdaptedJacobian κ Φ
  let U := intrinsicNormalizedBackground h κ Φ u
  let A (x : M) := euclideanJacobian (fderiv ℝ J (U x))
  let S (x : M) : Mat₂ := (1 / 2 : ℝ) • (A x + (A x)ᵀ)
  have hQ := intrinsicAdaptedJacobian_smooth κ Φ hκ hImm hΦ
  have hU := intrinsicNormalizedBackground_smooth h κ Φ u hκ hImm hΦ hu
  have hA (i j : Fin 2) : Smooth (fun x => A x i j) := by
    have hf : ContDiff ℝ ∞ (fun z : E =>
        (fderiv ℝ J z (EuclideanSpace.single j (1 : ℝ))) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
        ((hJ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    simpa only [A, euclideanJacobian_apply_axis, Function.comp_def] using hf.contMDiff.comp hU
  have hS (i j : Fin 2) : Smooth (fun x => S x i j) := by
    simp only [S, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, transpose_apply]
    exact (contMDiff_const (c := (1 / 2 : ℝ))).mul ((hA i j).add (hA j i))
  have hprod := smooth_matMul (smooth_matMul hQ hS) (fun i j => hQ j i)
  have hdet : Smooth (fun x => (Q x).det) := by
    simp only [Matrix.det_fin_two]
    exact ((hQ 0 0).mul (hQ 1 1)).sub ((hQ 0 1).mul (hQ 1 0))
  have hscale : Smooth (fun x => (C * (Q x).det)⁻¹) :=
    ((contMDiff_const (c := C)).mul hdet).inv₀ (fun x => mul_ne_zero hC (hQpos x).ne')
  intro i j
  exact hscale.mul (hprod i j)

/-- The logarithmic conductivity differential in the adapted coordinates. -/
def intrinsicPhysicalLogDerivative (Φ : M → E) (γ : M → ℝ) (i : Fin 2) : M → ℝ :=
  surfaceDevelopingDualDerivative Φ i (Real.log ∘ γ)

theorem intrinsicPhysicalLogDerivative_smooth (Φ : M → E) (γ : M → ℝ)
    (hΦ : ContMDiff HS IE ∞ Φ) (hΦImm : ∀ x, Injective (mfderiv HS IE Φ x))
    (hγ : Smooth γ) (hγpos : ∀ x, 0 < γ x) :
    ∀ i, Smooth (intrinsicPhysicalLogDerivative Φ γ i) := by
  apply intrinsicDual_smooth Φ hΦ hΦImm
  intro x
  exact (Real.contDiffAt_log.mpr (hγpos x).ne').contMDiffAt.comp x (hγ x)

omit [IsManifold HS ∞ M] in
/-- The quotient of the difference from the flat principal matrix. -/
def physicalPrincipalDifference (h : ℝ) (B : Fin 2 → Fin 2 → M → ℝ) :
    Fin 2 → Fin 2 → M → ℝ :=
  fun i j x => (B i j x - (if i = j then 1 else 0)) / h

/-- Exact smooth global fields consumed by the physical distributional inverse.
All coframe derivatives use the adapted map `Φ`. -/
theorem intrinsicPhysicalCoefficients_smooth_readout
    (p h C : ℝ) (hh : h ≠ 0) (hC : C ≠ 0) (J : E → E) (hJ : ContDiff ℝ ∞ J)
    (κ Φ : M → E) (u γ : M → ℝ)
    (hκ : ContMDiff HS IE ∞ κ) (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (hΦ : ContMDiff HS IE ∞ Φ) (hΦImm : ∀ x, Injective (mfderiv HS IE Φ x))
    (hu : Smooth u) (hγ : Smooth γ) (hγpos : ∀ x, 0 < γ x)
    (hQpos : ∀ x, 0 < (intrinsicAdaptedJacobian κ Φ x).det) :
    let D := surfaceDevelopingDualDerivative Φ
    let a (i j : Fin 2) (x : M) := intrinsicPhysicalPrincipal C h J κ Φ u x i j
    let ℓ := intrinsicPhysicalLogDerivative Φ γ
    let E₀ := physicalPrincipalDifference h a
    let A (x : M) : Mat₂ := fun i j => a i j x
    let Ex (x : M) : Mat₂ := fun i j => E₀ i j x
    let Dx (x : M) (k : Fin 2) : Mat₂ := fun i j => D k (a i j) x
    let ℓx (x : M) : Covector := fun i => ℓ i x
    let ℓdx (x : M) (k : Fin 2) : Covector := fun i => D k (ℓ i) x
    let b := surfaceDevelopingPhysicalDrift Φ p h a ℓ
    let d (x : M) := correctionPhysicalMass p h (A x) (Dx x) (ℓx x)
    let r₂ (i j : Fin 2) (x : M) := h * E₀ i j x
    let r₁ (j : Fin 2) (x : M) := h * correctionAdjointDriftFactor p (Ex x) (A x) (Dx x) (ℓx x) j
    let r₀ (x : M) := h * correctionAdjointMassFactor p h (Ex x) (A x) (Dx x) (ℓx x) (ℓdx x)
    (∀ i j, Smooth (a i j)) ∧ (∀ i, Smooth (b i)) ∧ Smooth d ∧
    (∀ k i j, Smooth (D k (a i j))) ∧ (∀ l k i j, Smooth (D l (D k (a i j)))) ∧
    (∀ k i, Smooth (D k (b i))) ∧
    (∀ i j, Smooth (r₂ i j)) ∧ (∀ i, Smooth (r₁ i)) ∧ Smooth r₀ ∧
    (∀ i j x, a i j x = (if i = j then 1 else 0) + r₂ i j x) ∧
    (∀ j x, (∑ i, (D i (a j i) x + D i (a i j) x)) - b j x =
      (if j = 0 then -(p / h) else 0) + r₁ j x / h) ∧
    (∀ x, (∑ i, ∑ j, D j (D i (a i j)) x) -
      (∑ j, D j (b j) x) + d x = (p - 1) / h^2 + r₀ x / h^2) := by
  intro D a ℓ E₀ A Ex Dx ℓx ℓdx b d r₂ r₁ r₀
  have ha : ∀ i j, Smooth (a i j) :=
    intrinsicPhysicalPrincipal_smooth C h hC J hJ κ Φ u hκ hImm hΦ hu hQpos
  have hℓ : ∀ i, Smooth (ℓ i) := intrinsicPhysicalLogDerivative_smooth Φ γ hΦ hΦImm hγ hγpos
  have hD {f : M → ℝ} (hf : Smooth f) (k : Fin 2) : Smooth (D k f) :=
    intrinsicDual_smooth Φ hΦ hΦImm hf k
  have ha₁ (k i j : Fin 2) := hD (ha i j) k
  have hE (i j : Fin 2) : Smooth (E₀ i j) := by
    change Smooth (fun x => (a i j x - (if i = j then 1 else 0)) / h)
    simp only [div_eq_mul_inv]
    exact ((ha i j).sub (contMDiff_const (c := if i = j then 1 else 0))).mul
        (contMDiff_const (c := h⁻¹))
  have hEeq (x : M) :
      Matrix.of (fun i j => a i j x) - (1 : Mat₂) = h • Matrix.of (fun i j => E₀ i j x) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    change a i j x - (if i = j then 1 else 0) =
      h * ((a i j x - (if i = j then 1 else 0)) / h)
    field_simp [hh]
  have hCol (i j : Fin 2) : Smooth (fun x => D i (a i j) x + ℓ i x * a i j x) :=
    (ha₁ i i j).add ((hℓ i).mul (ha i j))
  have hb (j : Fin 2) : Smooth (b j) := by
    simp only [b, surfaceDevelopingPhysicalDrift, Fin.sum_univ_two]
    exact ((contMDiff_const (c := p / h)).mul (ha 0 j)).add ((hCol 0 j).add (hCol 1 j))
  have hColMass (i : Fin 2) : Smooth (fun x => Dx x i i 0 + ℓx x i * A x i 0) := hCol i 0
  have hMass : Smooth d := by
    have hLead : Smooth (fun x => (p - 1) / h^2 + ((p - 1) / h^2) * ((A x - 1) 0 0)) :=
      contMDiff_const.add (contMDiff_const.mul ((ha 0 0).sub contMDiff_const))
    simp only [d, correctionPhysicalMass, correctionColumnDivergence, Fin.sum_univ_two,
      div_eq_mul_inv]
    exact hLead.add (((hColMass 0).add (hColMass 1)).mul (contMDiff_const (c := h⁻¹)))
  have hR₁ (j : Fin 2) : Smooth (r₁ j) := by
    have hTerm (i : Fin 2) : Smooth (fun x => Dx x i i j - ℓx x i * A x i j) :=
      (ha₁ i i j).sub ((hℓ i).mul (ha i j))
    simp only [r₁, correctionAdjointDriftFactor, Fin.sum_univ_two]
    exact (contMDiff_const (c := h)).mul
        (((hTerm 0).add (hTerm 1)).sub ((contMDiff_const (c := p)).mul (hE 0 j)))
  have hR₀ : Smooth r₀ := by
    have lead : Smooth (fun x => (p - 1) * Ex x 0 0) := contMDiff_const.mul (hE 0 0)
    have drift : Smooth (fun x => (1 - p) * (Dx x 0 0 0 + Dx x 1 1 0)) :=
      contMDiff_const.mul ((ha₁ 0 0 0).add (ha₁ 1 1 0))
    have logTerm (i : Fin 2) : Smooth (fun x => ℓx x i * A x i 0) := (hℓ i).mul (ha i 0)
    have mixed (j i : Fin 2) : Smooth
        (fun x => h * ℓdx x j i * A x i j + h * ℓx x i * Dx x j i j) :=
      (((contMDiff_const (c := h)).mul (hD (hℓ i) j)).mul (ha i j)).add
        (((contMDiff_const (c := h)).mul (hℓ i)).mul (ha₁ j i j))
    simp only [r₀, correctionAdjointMassFactor, Fin.sum_univ_two]
    exact (contMDiff_const (c := h)).mul
        (((lead.add drift).add ((logTerm 0).add (logTerm 1))).sub
          (((mixed 0 0).add (mixed 0 1)).add ((mixed 1 0).add (mixed 1 1))))
  exact ⟨ha, hb, hMass, ha₁, fun l k i j => hD (ha₁ k i j) l,
    fun k i => hD (hb i) k, fun i j => (contMDiff_const (c := h)).mul (hE i j), hR₁, hR₀,
    surfaceDevelopingPhysicalCoefficients_readout Φ p h hh a E₀ ℓ hEeq
      (intrinsicPhysicalPrincipal_symm C h J κ Φ u) ha hℓ ha₁⟩

/-- On an actual adapted inverse sheet, the principal reads the radial
congruence at the original inverse coordinate, with normalization by
the adapted first coordinate. -/
theorem intrinsicPhysicalPrincipal_eq_adaptedSheet
    {ι : Type*} [T2Space M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ i, (c i).source)
    (p C h r : ℝ) (hr : 0 < r) (J : E → E)
    (hJ : ∀ a, r < ‖a‖ → J =ᶠ[𝓝 a] radialPFlux p)
    (κ Φ : M → E) (u : M → ℝ)
    (hκ : ContMDiff HS IE ∞ κ) (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (hΦ : ContMDiff HS IE ∞ Φ) (hu : Smooth u)
    (e : OpenPartialHomeomorph M E) (he : EqOn e κ e.source)
    (heInt : e.source ⊆ (HS).interior M)
    (F : E ≃ₜ E) (hF : EqOn (Φ ∘ e.symm) F e.target)
    {z : E} (hz : F.symm z ∈ e.target)
    (ha : r < ‖(h * Real.exp (-(z 0 / h))) • gradient (u ∘ e.symm) (F.symm z)‖) :
    let Q := euclideanJacobian (fderiv ℝ (F : E → E) (F.symm z))
    let a := (h * Real.exp (-(z 0 / h))) • gradient (u ∘ e.symm) (F.symm z)
    intrinsicPhysicalPrincipal C h J κ Φ u ((e.transHomeomorph F).symm z) =
      (C * Q.det)⁻¹ • (Q * euclideanJacobian (fderiv ℝ (radialPFlux p) a) * Qᵀ) := by
  let y := F.symm z
  let x := e.symm y
  have hx : x ∈ e.source := e.map_target hz
  have hxy : κ x = y := (he hx).symm.trans (e.right_inv hz)
  have hΦx : Φ x = z := (hF hz).trans (F.apply_symm_apply z)
  have hΦi (i : Fin 2) : Smooth (fun w => Φ w i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp hΦ
  have hQ := intrinsicAdaptedJacobian_eq_localSheet c hc hCov κ Φ hκ hImm hΦi
    e he heInt F hF hz
  have hNear : u =ᶠ[𝓝 x] (u ∘ e.symm) ∘ κ := by
    filter_upwards [e.open_source.mem_nhds hx] with w hw
    change u w = u (e.symm (κ w))
    rw [← he hw, e.left_inv hw]
  have hfd : DifferentiableAt ℝ (u ∘ e.symm) (κ x) := by
    rw [hxy]
    exact ((contDiffOn_developingBranch_read c hc hCov κ hκ hImm e he heInt u hu).contDiffAt
      (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hU := developedIntrinsicCovector_eq_of_eventuallyEq κ hImm u (u ∘ e.symm)
    ((hκ x).mdifferentiableAt (by simp)) hfd hNear
  have hA : intrinsicNormalizedBackground h κ Φ u x =
      (h * Real.exp (-(z 0 / h))) • gradient (u ∘ e.symm) y := by
    rw [intrinsicNormalizedBackground, hU, WithLp.toLp_ofLp, hxy, hΦx]
  exact intrinsicPhysicalPrincipal_eq_read p C h r hr J hJ κ Φ u _ _ hQ hA ha

/-- The adapted coframe reads the ordinary logarithmic conductivity
differential on an actual inverse branch. -/
theorem intrinsicPhysicalLogDerivative_eq_adaptedSheet
    {ι : Type*} [T2Space M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ i, (c i).source)
    (Φ : M → E) (γ : M → ℝ)
    (hΦ : ContMDiff HS IE ∞ Φ) (hImm : ∀ x, Injective (mfderiv HS IE Φ x))
    (hγ : Smooth γ) (hγpos : ∀ x, 0 < γ x)
    (e : OpenPartialHomeomorph M E) (he : EqOn e Φ e.source)
    (heInt : e.source ⊆ (HS).interior M) {z : E} (hz : z ∈ e.target) (i : Fin 2) :
    intrinsicPhysicalLogDerivative Φ γ i (e.symm z) =
      fderiv ℝ ((Real.log ∘ γ) ∘ e.symm) z (chartAxis i) := by
  have hLog : Smooth (Real.log ∘ γ) := fun x =>
    (Real.contDiffAt_log.mpr (hγpos x).ne').contMDiffAt.comp x (hγ x)
  exact (fderiv_developingBranch_eq_dualDerivative c hc hCov Φ hΦ hImm
    e he heInt (Real.log ∘ γ) hLog hz i).symm

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.intrinsicPhysicalPrincipal_eq_read
#print axioms PLaplaceGenus.Wolff.intrinsicPhysicalPrincipal_smooth

#print axioms PLaplaceGenus.Wolff.intrinsicPhysicalCoefficients_smooth_readout

#print axioms PLaplaceGenus.Wolff.intrinsicPhysicalPrincipal_eq_adaptedSheet
#print axioms PLaplaceGenus.Wolff.intrinsicPhysicalLogDerivative_eq_adaptedSheet
