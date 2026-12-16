import CoordinatePiola
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section

open Filter Function Set InnerProductSpace Laplacian Matrix
open scoped ContDiff Topology BigOperators

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem partial_partial_eq {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- The planar Laplacian as the sum of the iterated coordinate partial derivatives. -/
theorem planar_laplacian_eq_sum_partial {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = ∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp [iteratedFDeriv_two_apply, partial_partial_eq hf]

private theorem partial_differentiableAt {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    DifferentiableAt ℝ (fun y => fderiv ℝ f y v) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const v)

private theorem partial_weighted {s u : E → ℝ} {x : E} (hs : ContDiffAt ℝ 2 s x)
    (hu : ContDiffAt ℝ 2 u x) (i : Fin 2) :
    fderiv ℝ (fun y => s y ^ 2 * fderiv ℝ u y (e i)) x (e i) =
      2 * s x * fderiv ℝ s x (e i) * fderiv ℝ u x (e i) +
        s x ^ 2 * fderiv ℝ (fun y => fderiv ℝ u y (e i)) x (e i) := by
  have hs1 : DifferentiableAt ℝ s x := hs.differentiableAt (by norm_num)
  have h : HasFDerivAt (fun y => s y ^ 2 * fderiv ℝ u y (e i)) _ x := (hs1.hasFDerivAt.pow 2).mul (partial_differentiableAt hu (e i)).hasFDerivAt
  rw [h.fderiv]
  simp
  ring

private theorem partial_product {s u : E → ℝ} {x : E} (hs : ContDiffAt ℝ 2 s x)
    (hu : ContDiffAt ℝ 2 u x) (i : Fin 2) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => s z * u z) y (e i)) x (e i) =
      fderiv ℝ (fun y => fderiv ℝ s y (e i)) x (e i) * u x +
        2 * fderiv ℝ s x (e i) * fderiv ℝ u x (e i) +
          s x * fderiv ℝ (fun y => fderiv ℝ u y (e i)) x (e i) := by
  have hev : (fun y => fderiv ℝ (fun z => s z * u z) y (e i)) =ᶠ[𝓝 x]
      fun y => s y * fderiv ℝ u y (e i) + u y * fderiv ℝ s y (e i) := by
    filter_upwards [hs.eventually (by simp), hu.eventually (by simp)] with y hsy huy
    rw [fderiv_fun_mul (hsy.differentiableAt (by norm_num)) (huy.differentiableAt (by norm_num))]
    simp
  rw [hev.fderiv_eq]
  have hs1 : DifferentiableAt ℝ s x := hs.differentiableAt (by norm_num)
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have h : HasFDerivAt (fun y => s y * fderiv ℝ u y (e i) + u y * fderiv ℝ s y (e i)) _ x :=
    (hs1.hasFDerivAt.mul (partial_differentiableAt hu (e i)).hasFDerivAt).add
    (hu1.hasFDerivAt.mul (partial_differentiableAt hs (e i)).hasFDerivAt)
  rw [h.fderiv]
  simp
  ring

/-- **Liouville transform, square-weight form.** For a `C²` weight `s` and a `C²` potential `u`,
the divergence of the flux `s² ∇u` equals `s Δ(s u) - s (Δ s) u` at every point. -/
theorem coordinateDivergence_sq_weight_eq {s u : E → ℝ} {x : E} (hs : ContDiffAt ℝ 2 s x)
    (hu : ContDiffAt ℝ 2 u x) :
    coordinateDivergence (fun y => WithLp.toLp 2 (fun j => s y ^ 2 * fderiv ℝ u y (e j))) x =
      s x * Δ (fun y => s y * u y) x - s x * Δ s x * u x := by
  rw [coordinateDivergence_eq_sum, planar_laplacian_eq_sum_partial (hs.mul hu),
    planar_laplacian_eq_sum_partial hs]
  simp only [partial_weighted hs hu, partial_product hs hu, Fin.sum_univ_two]
  ring

/-- Chart divergence depends only on the germ of the vector field. -/
theorem coordinateDivergence_congr_nhds {V W : E → E} {x : E} (h : V =ᶠ[𝓝 x] W) :
    coordinateDivergence V x = coordinateDivergence W x := by
  rw [coordinateDivergence_eq_sum, coordinateDivergence_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (fun y => V y i) =ᶠ[𝓝 x] fun y => W y i :=
    h.mono fun _ hy => congrArg (fun z : E => z i) hy
  rw [hi.fderiv_eq]

/-- The Liouville potential `q = Δ√σ / √σ` of a conductivity `σ`. -/
def liouvillePotential (σ : E → ℝ) (y : E) : ℝ :=
  Δ (fun z => √(σ z)) y / √(σ y)

/-- **Liouville transform.** For a positive `C²` conductivity `σ` and a `C²` potential `u`,
with `w = √σ u` and `q = Δ√σ / √σ`,
`div (σ ∇u) = √σ (Δ w - q w)` at the point. -/
theorem coordinateDivergence_conductivity_eq_liouville {σ u : E → ℝ} {x : E}
    (hσ : ContDiffAt ℝ 2 σ x) (hpos : 0 < σ x) (hu : ContDiffAt ℝ 2 u x) :
    coordinateDivergence (fun y => WithLp.toLp 2 (fun j => σ y * fderiv ℝ u y (e j))) x =
      √(σ x) * (Δ (fun y => √(σ y) * u y) x -
        liouvillePotential σ x * (√(σ x) * u x)) := by
  have hs : ContDiffAt ℝ 2 (fun y => √(σ y)) x := hσ.sqrt hpos.ne'
  have hev : (fun y => WithLp.toLp 2 (fun j => σ y * fderiv ℝ u y (e j)) : E → E) =ᶠ[𝓝 x]
      fun y => WithLp.toLp 2 (fun j => √(σ y) ^ 2 * fderiv ℝ u y (e j)) := by
    filter_upwards [hσ.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
    rw [Real.sq_sqrt hy.le]
  rw [coordinateDivergence_congr_nhds hev, coordinateDivergence_sq_weight_eq hs hu,
    liouvillePotential]
  have hsx : √(σ x) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp

/-- The Liouville identity on an open set. -/
theorem coordinateDivergence_conductivity_eq_liouville_on {S : Set E} (hS : IsOpen S)
    {σ u : E → ℝ} (hσ : ContDiffOn ℝ 2 σ S) (hpos : ∀ x ∈ S, 0 < σ x)
    (hu : ContDiffOn ℝ 2 u S) {x : E} (hx : x ∈ S) :
    coordinateDivergence (fun y => WithLp.toLp 2 (fun j => σ y * fderiv ℝ u y (e j))) x =
      √(σ x) * (Δ (fun y => √(σ y) * u y) x -
        liouvillePotential σ x * (√(σ x) * u x)) :=
  coordinateDivergence_conductivity_eq_liouville (hσ.contDiffAt (hS.mem_nhds hx)) (hpos x hx)
    (hu.contDiffAt (hS.mem_nhds hx))

/-- **Liouville reduction.** On an open set, `u` solves the conductivity equation
`div (σ ∇u) = 0` iff `w = √σ u` solves the Schrödinger equation `Δ w = q w`,
`q = Δ√σ / √σ`. -/
theorem conductivity_eq_zero_iff_schrodinger {S : Set E} (hS : IsOpen S)
    {σ u : E → ℝ} (hσ : ContDiffOn ℝ 2 σ S) (hpos : ∀ x ∈ S, 0 < σ x)
    (hu : ContDiffOn ℝ 2 u S) :
    (∀ x ∈ S, coordinateDivergence
        (fun y => WithLp.toLp 2 (fun j => σ y * fderiv ℝ u y (e j))) x = 0) ↔
      ∀ x ∈ S, Δ (fun y => √(σ y) * u y) x =
        liouvillePotential σ x * (√(σ x) * u x) := by
  refine forall₂_congr fun x hx => ?_
  rw [coordinateDivergence_conductivity_eq_liouville_on hS hσ hpos hu hx,
    mul_eq_zero, sub_eq_zero, or_iff_right (Real.sqrt_pos.2 (hpos x hx)).ne']

/-- The scalar conductivity `σ • 1` in matrix form gives the flux `σ ∇u`. -/
theorem scalarConductivity_mulVec (σ : ℝ) (v : Fin 2 → ℝ) :
    (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v = fun j => σ * v j := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

/-- **Liouville transform for an isothermal coefficient.** If a coefficient field equals
`σ • 1` on an open set, its chart divergence there is the Liouville expression. -/
theorem coordinateDivergence_isothermal_eq_liouville {S : Set E} (hS : IsOpen S)
    {C : E → Matrix (Fin 2) (Fin 2) ℝ} {σ u : E → ℝ}
    (hC : ∀ y ∈ S, C y = σ y • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hσ : ContDiffOn ℝ 2 σ S) (hpos : ∀ x ∈ S, 0 < σ x)
    (hu : ContDiffOn ℝ 2 u S) {x : E} (hx : x ∈ S) :
    coordinateDivergence (fun y => WithLp.toLp 2 (C y *ᵥ fun j => fderiv ℝ u y (e j))) x =
      √(σ x) * (Δ (fun y => √(σ y) * u y) x -
        liouvillePotential σ x * (√(σ x) * u x)) := by
  have hev : (fun y => WithLp.toLp 2 (C y *ᵥ fun j => fderiv ℝ u y (e j)) : E → E) =ᶠ[𝓝 x]
      fun y => WithLp.toLp 2 (fun j => σ y * fderiv ℝ u y (e j)) := by
    filter_upwards [hS.mem_nhds hx] with y hy
    rw [hC y hy, scalarConductivity_mulVec]
  rw [coordinateDivergence_congr_nhds hev]
  exact coordinateDivergence_conductivity_eq_liouville_on hS hσ hpos hu hx

/-- Isothermal form of the reduction: for a coefficient equal to `σ • 1` on an open set,
`div (C ∇u) = 0` there iff `√σ u` solves `Δ w = q w`. -/
theorem isothermal_conductivity_eq_zero_iff_schrodinger {S : Set E} (hS : IsOpen S)
    {C : E → Matrix (Fin 2) (Fin 2) ℝ} {σ u : E → ℝ}
    (hC : ∀ y ∈ S, C y = σ y • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hσ : ContDiffOn ℝ 2 σ S) (hpos : ∀ x ∈ S, 0 < σ x)
    (hu : ContDiffOn ℝ 2 u S) :
    (∀ x ∈ S, coordinateDivergence
        (fun y => WithLp.toLp 2 (C y *ᵥ fun j => fderiv ℝ u y (e j))) x = 0) ↔
      ∀ x ∈ S, Δ (fun y => √(σ y) * u y) x =
        liouvillePotential σ x * (√(σ x) * u x) := by
  rw [← conductivity_eq_zero_iff_schrodinger hS hσ hpos hu]
  refine forall₂_congr fun x hx => ?_
  rw [coordinateDivergence_isothermal_eq_liouville hS hC hσ hpos hu hx,
    coordinateDivergence_conductivity_eq_liouville_on hS hσ hpos hu hx]

private theorem euclideanJacobian_apply_basis (A : E →L[ℝ] E) (k j : Fin 2) :
    euclideanJacobian A k j = A (e j) k := by
  rw [euclideanJacobian, LinearMap.toMatrix_apply]
  rfl

/-- Chain rule for the coordinate covector of a pulled back potential. -/
theorem coordinateCovector_comp {u' : E → ℝ} {φ : E → E} {y : E}
    (hu' : DifferentiableAt ℝ u' (φ y)) (hφ : DifferentiableAt ℝ φ y) :
    (fun j => fderiv ℝ (u' ∘ φ) y (e j)) =
      (euclideanJacobian (fderiv ℝ φ y))ᵀ *ᵥ fun k => fderiv ℝ u' (φ y) (e k) := by
  funext j
  rw [fderiv_comp y hu' hφ, ContinuousLinearMap.comp_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, euclideanJacobian_apply_basis]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (fderiv ℝ φ y (e j))]
  simp

/-- **Liouville transform in an isothermal chart.** Let `φ` be a `C²` chart with positive
Jacobian `J` pushing the coefficient field `C` to the scalar field `σ • 1`, that is
`det J⁻¹ • (J C Jᵀ) = σ ∘ φ • 1` near `x`, and let `u = u' ∘ φ` near `x`. Then
`div (C ∇u) (x) = det J(x) · √σ (Δ w' - q w')(φ x)` with `w' = √σ u'`, `q = Δ√σ / √σ`. -/
theorem coordinateDivergence_isothermalChart_eq_liouville {φ : E → E}
    {C : E → Matrix (Fin 2) (Fin 2) ℝ} {σ u u' : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (hdet : 0 < (euclideanJacobian (fderiv ℝ φ x)).det)
    (hpush : ∀ᶠ y in 𝓝 x, (euclideanJacobian (fderiv ℝ φ y)).det⁻¹ •
      (euclideanJacobian (fderiv ℝ φ y) * C y * (euclideanJacobian (fderiv ℝ φ y))ᵀ) =
        σ (φ y) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hσ : ContDiffAt ℝ 2 σ (φ x)) (hpos : 0 < σ (φ x))
    (hu' : ContDiffAt ℝ 2 u' (φ x)) (hu : u =ᶠ[𝓝 x] u' ∘ φ) :
    coordinateDivergence (fun y => WithLp.toLp 2 (C y *ᵥ fun j => fderiv ℝ u y (e j))) x =
      (euclideanJacobian (fderiv ℝ φ x)).det * (√(σ (φ x)) *
        (Δ (fun z => √(σ z) * u' z) (φ x) -
          liouvillePotential σ (φ x) * (√(σ (φ x)) * u' (φ x)))) := by
  let W : E → E := fun z => WithLp.toLp 2 (fun j => σ z * fderiv ℝ u' z (e j))
  have hW : DifferentiableAt ℝ W (φ x) := by
    rw [differentiableAt_euclidean]
    intro j
    exact (hσ.differentiableAt (by norm_num)).mul (partial_differentiableAt hu' (e j))
  have hV : ∀ᶠ y in 𝓝 x, WithLp.ofLp (W (φ y)) =
      (euclideanJacobian (fderiv ℝ φ y)).det⁻¹ • (euclideanJacobian (fderiv ℝ φ y) *ᵥ
        WithLp.ofLp (WithLp.toLp 2 (C y *ᵥ fun j => fderiv ℝ u y (e j)) : E)) := by
    filter_upwards [hpush, hu.eventuallyEq_nhds, hφ.eventually (by simp),
      hφ.continuousAt.tendsto.eventually (hu'.eventually (by simp))] with y hp hy hφy hu'y
    have hg : (fun j => fderiv ℝ u y (e j)) = fun j => fderiv ℝ (u' ∘ φ) y (e j) := by
      rw [hy.fderiv_eq]
    rw [WithLp.ofLp_toLp, hg, coordinateCovector_comp (hu'y.differentiableAt (by norm_num))
      (hφy.differentiableAt (by norm_num)), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.smul_mulVec, hp, scalarConductivity_mulVec]
  have hpi := coordinateDivergence_piola hφ hW hdet hV
  rw [coordinateDivergence_conductivity_eq_liouville hσ hpos hu'] at hpi
  rw [hpi, ← mul_assoc, mul_inv_cancel₀ hdet.ne', one_mul]

/-- Pointwise isothermal-chart form of the reduction: `div (C ∇u) = 0` at `x` iff
`w' = √σ u'` solves `Δ w' = q w'` at `φ x`. -/
theorem isothermalChart_conductivity_eq_zero_iff_schrodinger {φ : E → E}
    {C : E → Matrix (Fin 2) (Fin 2) ℝ} {σ u u' : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (hdet : 0 < (euclideanJacobian (fderiv ℝ φ x)).det)
    (hpush : ∀ᶠ y in 𝓝 x, (euclideanJacobian (fderiv ℝ φ y)).det⁻¹ •
      (euclideanJacobian (fderiv ℝ φ y) * C y * (euclideanJacobian (fderiv ℝ φ y))ᵀ) =
        σ (φ y) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hσ : ContDiffAt ℝ 2 σ (φ x)) (hpos : 0 < σ (φ x))
    (hu' : ContDiffAt ℝ 2 u' (φ x)) (hu : u =ᶠ[𝓝 x] u' ∘ φ) :
    coordinateDivergence (fun y => WithLp.toLp 2 (C y *ᵥ fun j => fderiv ℝ u y (e j))) x = 0 ↔
      Δ (fun z => √(σ z) * u' z) (φ x) =
        liouvillePotential σ (φ x) * (√(σ (φ x)) * u' (φ x)) := by
  rw [coordinateDivergence_isothermalChart_eq_liouville hφ hdet hpush hσ hpos hu' hu,
    mul_eq_zero, or_iff_right hdet.ne', mul_eq_zero, or_iff_right (Real.sqrt_pos.2 hpos).ne',
    sub_eq_zero]

/-- A coordinate change normalizing a density `N` pushes `σ • N` to the scalar `σ • 1`. -/
theorem isothermal_push_smul {P N : Matrix (Fin 2) (Fin 2) ℝ} (σ : ℝ)
    (hN : P.det⁻¹ • (P * N * Pᵀ) = 1) :
    P.det⁻¹ • (P * (σ • N) * Pᵀ) = σ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm, hN]

end PLaplaceGenus

#print axioms PLaplaceGenus.planar_laplacian_eq_sum_partial
#print axioms PLaplaceGenus.coordinateDivergence_sq_weight_eq
#print axioms PLaplaceGenus.coordinateDivergence_conductivity_eq_liouville
#print axioms PLaplaceGenus.coordinateDivergence_conductivity_eq_liouville_on
#print axioms PLaplaceGenus.conductivity_eq_zero_iff_schrodinger
#print axioms PLaplaceGenus.coordinateDivergence_isothermal_eq_liouville
#print axioms PLaplaceGenus.isothermal_conductivity_eq_zero_iff_schrodinger

#print axioms PLaplaceGenus.coordinateDivergence_isothermalChart_eq_liouville
#print axioms PLaplaceGenus.isothermalChart_conductivity_eq_zero_iff_schrodinger