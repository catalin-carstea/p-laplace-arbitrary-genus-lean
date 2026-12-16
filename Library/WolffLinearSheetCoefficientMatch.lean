import WolffLiteralLinearPiola
import WolffSurfaceDevelopingFlatTranspose
import Proof.WolffPhysicalAdjointCoefficients
import WolffTestedPhysicalEquation

noncomputable section

open Filter Function Set Matrix TopologicalSpace TauCeti
open scoped ContDiff Topology Matrix BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "∂" => adaptedChartPartial

private theorem physicalWolffFluxWeight_smooth (p h : ℝ) :
    ContDiff ℝ ∞ (physicalWolffFluxWeight p h) := by
  have hv : ContDiff ℝ ∞ (fun x : E => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  exact contDiff_const.mul (((contDiff_const.mul hv).div_const h).exp)

private theorem partial_physicalWolffFluxWeight (p h : ℝ) (i : Fin 2) (x : E) :
    ∂ i (physicalWolffFluxWeight p h) x =
      physicalWolffFluxWeight p h x * (if i = 0 then (p-1)/h else 0) := by
  let e := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let W := physicalWolffFluxWeight p h
  have he : HasFDerivAt W ((W x * ((p-1)/h)) • e) x := by
    have hd := (((e.hasFDerivAt (x := x)).const_mul ((p-1)/h)).exp).const_mul (h ^ (1-p))
    have hf : (fun y => h ^ (1-p) * Real.exp (((p-1)/h) * e y)) = W := by
      funext y
      unfold W physicalWolffFluxWeight
      rw [div_mul_eq_mul_div]
      rfl
    rw [← hf]
    simpa only [hf, W, physicalWolffFluxWeight, smul_smul, mul_assoc, div_mul_eq_mul_div] using hd
  unfold adaptedChartPartial
  rw [he.fderiv]
  change W x * ((p-1)/h) * (chartAxis i) 0 = _
  simp only [chartAxis, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
    PiLp.single, WithLp.ofLp_toLp, Pi.single_apply]
  by_cases hi : i = 0
  · simp [hi, W]
  · simp [hi, Ne.symm hi]

private theorem normalize_mul_physicalWolffFluxWeight
    {p h κ : ℝ} (hh : 0 < h) (hκ : 0 < κ)
    (γ : E → ℝ) {x : E} (hγ : 0 < γ x) :
    wolffAdaptedNormalization p h κ γ x * (κ * γ x * physicalWolffFluxWeight p h x) = h := by
  have hpow : h ^ (1-p) = h * (h ^ p)⁻¹ := by
    rw [show 1-p = 1 + (-p) by ring, Real.rpow_add hh, Real.rpow_one, Real.rpow_neg hh.le]
  unfold wolffAdaptedNormalization physicalWolffFluxWeight
  rw [hpow, Real.exp_neg]
  field_simp [hκ.ne', hγ.ne', Real.exp_ne_zero, (Real.rpow_pos_of_pos hh p).ne']

/-- On a true adapted sheet, the literal linear Piola coefficient and the
intrinsic physical principal, drift and mass have the same normalized reads. -/
theorem wolffLinearSheet_scaled_coefficients
    {O : Opens E} {p h κ : ℝ} (hp : 1 < p) (hh : 0 < h) (hκ : 0 < κ)
    (γ : E → ℝ) (hγ : ContDiffOn ℝ ∞ γ O) (hγpos : ∀ x ∈ O, 0 < γ x)
    (Q : E → Mat₂) (a : E → E) (hQ : ∀ x ∈ O, 0 < (Q x).det)
    (ha : ∀ x ∈ O, a x ≠ 0)
    (A : E → Mat₂) (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) O)
    (hRead : ∀ x ∈ O, A x = (κ * (Q x).det)⁻¹ •
      (Q x * euclideanJacobian (fderiv ℝ (radialPFlux p) (a x)) * (Q x)ᵀ)) :
    let S := wolffAdaptedNormalization p h κ γ
    let B := wolffAdaptedLinearFluxCoefficient p h γ Q a
    let D : E → Fin 2 → Mat₂ := fun x k i j => ∂ k (fun y => A y i j) x
    let L : E → Covector := fun x i => ∂ i γ x / γ x
    (∀ i j, ContDiffOn ℝ ∞ (B i j) O) ∧
    (∀ i j, EqOn (fun x => h^2 * A x i j) (fun x => h * B i j x * S x) O) ∧
    (∀ j, EqOn (fun x => h^2 * correctionPhysicalDrift p h (A x) (D x) (L x) j)
      (fun x => (h * ∑ i, ∂ i (B i j) x) * S x + B j 0 x * S x) O) ∧
    EqOn (fun x => h^2 * correctionPhysicalMass p h (A x) (D x) (L x))
      (fun x => (∑ i, ∂ i (B i 0) x) * S x) O := by
  intro S B D L
  let W := physicalWolffFluxWeight p h
  let K (x : E) := κ * γ x * W x
  have hW : ContDiff ℝ ∞ W := physicalWolffFluxWeight_smooth p h
  have hK : ContDiffOn ℝ ∞ K O := (contDiffOn_const.mul hγ).mul hW.contDiffOn
  have hAB (i j : Fin 2) : EqOn (B i j) (fun x => K x * A x i j) O := by
    intro x hx
    have hd : DifferentiableAt ℝ (radialPFlux p) (a x) :=
      (hasFDerivAt_radialPFlux_ne_zero p (ha x hx)).differentiableAt
    change wolffAdaptedLinearFluxCoefficient p h γ Q a i j x = K x * A x i j
    rw [wolffAdaptedLinearFluxCoefficient_eq_piola hp hh γ Q a (hQ x hx) hd, hRead x hx]
    simp only [Matrix.smul_apply,smul_eq_mul,K,W]
    field_simp [hκ.ne', (hQ x hx).ne']
  have hSymm (x : E) (hx : x ∈ O) (i j : Fin 2) : A x j i = A x i j := by
    have hs : (A x)ᵀ = A x := by
      rw [hRead x hx]
      simp only [transpose_smul, transpose_mul, transpose_transpose,
        transpose_euclideanJacobian_radialPFlux p (ha x hx), Matrix.mul_assoc]
    exact congrArg (fun M : Mat₂ => M i j) hs
  have hKS (x : E) (hx : x ∈ O) : K x * S x = h := by
    rw [mul_comm]
    exact normalize_mul_physicalWolffFluxWeight (p := p) hh hκ γ (hγpos x hx)
  have hDb (x : E) (hx : x ∈ O) (i j : Fin 2) :
      ∂ i (B i j) x * S x =
        h * (D x i i j + L x i * A x i j) +
          (if i = 0 then (p-1) * A x i j else 0) := by
    have hg := (hγ.contDiffAt (O.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hKd := (hK.contDiffAt (O.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hAd := ((hA i j).contDiffAt (O.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hBD := ((hAB i j).eventuallyEq_of_mem (O.isOpen.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
    have hKread : ∂ i K x = K x * (L x i + if i = 0 then (p-1)/h else 0) := by
      have hk : HasFDerivAt K
          ((κ * γ x) • fderiv ℝ W x + W x • (κ • fderiv ℝ γ x)) x :=
        (hg.hasFDerivAt.const_mul κ).mul (hW.differentiable (by simp) x).hasFDerivAt
      rw [adaptedChartPartial, hk.fderiv]
      simp only [add_apply,smul_apply,smul_eq_mul]
      change _ * ∂ i W x + _ = _
      rw [partial_physicalWolffFluxWeight p h i x]
      dsimp [L,K]
      field_simp [(hγpos x hx).ne']
      simp only [W, adaptedChartPartial]
      ring
    unfold adaptedChartPartial
    rw [hBD,fderiv_fun_mul hKd hAd]
    simp only [add_apply,smul_apply,smul_eq_mul]
    change (_ * ∂ i (fun y => A y i j) x + _ * ∂ i K x) * S x = _
    rw [hKread]
    dsimp [D]
    have he : (K x * D x i i j + A x i j * (K x *
        (L x i + if i = 0 then (p-1)/h else 0))) * S x =
        (D x i i j + L x i * A x i j +
          (if i = 0 then (p-1)/h else 0) * A x i j) * (K x * S x) := by ring
    rw [he, hKS x hx]
    by_cases hi : i = 0 <;> simp [hi] <;> field_simp [hh.ne'] <;> ring
  have hBS (x : E) (hx : x ∈ O) (i j : Fin 2) : B i j x * S x = h * A x i j := by
    rw [hAB i j hx, mul_right_comm, hKS x hx]
  have hSum (x : E) (hx : x ∈ O) (j : Fin 2) :
      (∑ i, ∂ i (B i j) x) * S x =
        h * correctionColumnDivergence (A x) (D x) (L x) j + (p-1) * A x 0 j := by
    rw [Finset.sum_mul]
    simp only [hDb x hx, Finset.sum_add_distrib, ← Finset.mul_sum, correctionColumnDivergence]
    simp
  refine ⟨fun i j => (hK.mul (hA i j)).congr (hAB i j), ?_, ?_, ?_⟩
  · intro i j x hx
    change h^2 * A x i j = h * B i j x * S x
    rw [mul_assoc,hBS x hx]
    ring
  · intro j x hx
    change h^2 * correctionPhysicalDrift p h (A x) (D x) (L x) j =
      (h * ∑ i, ∂ i (B i j) x) * S x + B j 0 x * S x
    rw [mul_assoc,hSum x hx,hBS x hx,hSymm x hx 0 j]
    unfold correctionPhysicalDrift
    simp only [Matrix.sub_apply, Matrix.one_apply]
    by_cases hj : j = 0
    · simp [hj]
      field_simp [hh.ne']
      ring
    · simp [hj, Ne.symm hj]
      field_simp [hh.ne']
      ring
  · intro x hx
    change h^2 * correctionPhysicalMass p h (A x) (D x) (L x) =
      (∑ i, ∂ i (B i 0) x) * S x
    rw [hSum x hx]
    unfold correctionPhysicalMass
    simp only [Matrix.sub_apply, Matrix.one_apply, ite_true]
    field_simp [hh.ne']
    ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.wolffLinearSheet_scaled_coefficients
