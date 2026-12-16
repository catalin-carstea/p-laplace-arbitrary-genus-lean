-- Backport of the semilinear `PiTensorProduct.ext`, `PiTensorProduct.liftAux`,
-- `PiTensorProduct.lift` and `PiTensorProduct.map` (with `map_tprod`), which exist in
-- `Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean` of Mathlib
-- a7bad5ae42e320dcf36ebf887120108d5239c727 (the Mathlib pinned by Tau Ceti 66dd4d8). The project's
-- Mathlib 2ddf59c8 only has the `R`-linear versions under the same names, so the semilinear
-- declarations are given here under the primed names `extₛₗ`, `liftAuxₛₗ`, `liftₛₗ` and `mapₛₗ`
-- (same statements as upstream, with `σ`-semilinear maps). Statements and proofs are copied from
-- the cited file. The bridging lemmas `mapₛₗ_eq_map` and `liftₛₗ_eq_lift` (not upstream; there
-- both sides are the same declaration) identify the `RingHom.id` case with the old linear API.
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

@[expose] public section

open Function MultilinearMap
open scoped TensorProduct

namespace PiTensorProduct

variable {ι : Type*}
variable {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : R →+* S}
variable {s : ι → Type*} [∀ i, AddCommMonoid (s i)] [∀ i, Module R (s i)]
variable {E : Type*} [AddCommMonoid E] [Module S E]

/-- `PiTensorProduct.ext` for semilinear maps, from
`Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean` (Mathlib a7bad5ae). -/
theorem extₛₗ {φ₁ φ₂ : (⨂[R] i, s i) →ₛₗ[σ] E}
    (H : φ₁.compMultilinearMap (tprod R) = φ₂.compMultilinearMap (tprod R)) : φ₁ = φ₂ := by
  refine LinearMap.ext ?_
  refine fun z ↦
    PiTensorProduct.induction_on' z ?_ fun {x y} hx hy ↦ by rw [φ₁.map_add, φ₂.map_add, hx, hy]
  intro r f
  rw [tprodCoeff_eq_smul_tprod, φ₁.map_smulₛₗ, φ₂.map_smulₛₗ]
  apply _root_.congr_arg
  congrm $H f

/-- `PiTensorProduct.liftAux` for semilinear maps, from
`Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean` (Mathlib a7bad5ae). -/
def liftAuxₛₗ (φ : (Π i, s i) →ₘₛₗ[σ] E) : (⨂[R] i, s i) →+ E :=
  liftAddHom (fun p : R × Π i, s i ↦ σ p.1 • φ p.2)
    (fun z f i hf ↦ by simp_rw [map_coord_zero φ i hf, smul_zero])
    (fun f ↦ by rw [_root_.map_zero, zero_smul])
    (fun z f i m₁ m₂ ↦ by simp_rw [← smul_add, φ.map_update_add])
    (fun z₁ z₂ f ↦ by rw [← add_smul, map_add])
    fun z f i r ↦ by simp [φ.map_update_smul, smul_smul, mul_comm]

/-- From `Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean` (Mathlib a7bad5ae), as
`liftAux_tprod`. -/
theorem liftAuxₛₗ_tprod (φ : (Π i, s i) →ₘₛₗ[σ] E) (f : Π i, s i) :
    liftAuxₛₗ φ (tprod R f) = φ f := by
  simp only [liftAuxₛₗ, liftAddHom, tprod_eq_tprodCoeff_one, tprodCoeff, AddCon.coe_mk']
  conv_lhs => apply AddCon.lift_coe
  simp

/-- From `Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean` (Mathlib a7bad5ae), as
`liftAux_tprodCoeff`. -/
theorem liftAuxₛₗ_tprodCoeff (φ : (Π i, s i) →ₘₛₗ[σ] E) (z : R) (f : Π i, s i) :
    liftAuxₛₗ φ (tprodCoeff R z f) = σ z • φ f := rfl

/-- From `Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean` (Mathlib a7bad5ae), as
`liftAux.smul`. -/
theorem liftAuxₛₗ.smul {φ : (Π i, s i) →ₘₛₗ[σ] E} (r : R) (x : ⨂[R] i, s i) :
    liftAuxₛₗ φ (r • x) = σ r • liftAuxₛₗ φ x := by
  refine PiTensorProduct.induction_on' x ?_ ?_
  · intro z f
    simp_rw [smul_tprodCoeff' r z f, liftAuxₛₗ_tprodCoeff, smul_eq_mul, map_mul, mul_smul]
  · intro z y ihz ihy
    rw [smul_add, (liftAuxₛₗ φ).map_add, ihz, ihy, (liftAuxₛₗ φ).map_add, smul_add]

/-- `PiTensorProduct.lift` for semilinear maps, from
`Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean` (Mathlib a7bad5ae):
constructing a semilinear map `(⨂[R] i, s i) → E` given a `(Π i, s i) →ₘₛₗ[σ] E` with
the property that its composition with the canonical `(Π i, s i) →ₘₗ[R] E`
is the given multilinear map `φ`. -/
def liftₛₗ : ((Π i, s i) →ₘₛₗ[σ] E) ≃ₗ[S] (⨂[R] i, s i) →ₛₗ[σ] E where
  toFun φ := { liftAuxₛₗ φ with map_smul' := liftAuxₛₗ.smul }
  invFun φ' := φ'.compMultilinearMap (tprod R)
  left_inv φ := by
    ext
    simp [liftAuxₛₗ_tprod, LinearMap.compMultilinearMap]
  right_inv φ := by
    refine extₛₗ (MultilinearMap.ext fun _ ↦ ?_)
    simp [liftAuxₛₗ_tprod]
  map_add' φ₁ φ₂ := by
    refine extₛₗ (MultilinearMap.ext fun _ ↦ ?_)
    simp [liftAuxₛₗ_tprod]
  map_smul' r φ₂ := by
    refine extₛₗ (MultilinearMap.ext fun _ ↦ ?_)
    simp [liftAuxₛₗ_tprod]

/-- From `Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean` (Mathlib a7bad5ae), as
`lift.tprod`. -/
@[simp]
theorem liftₛₗ.tprod {φ : (Π i, s i) →ₘₛₗ[σ] E} (f : Π i, s i) : liftₛₗ φ (tprod R f) = φ f :=
  liftAuxₛₗ_tprod φ f

/-- From `Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean` (Mathlib a7bad5ae), as `lift_symm`. -/
@[simp]
theorem liftₛₗ_symm (φ' : (⨂[R] i, s i) →ₛₗ[σ] E) :
    liftₛₗ.symm φ' = φ'.compMultilinearMap (tprod R) :=
  rfl

section map

variable {R₂ : Type*} [CommSemiring R₂] {σ₁₂ : R →+* R₂}
  {t : ι → Type*} [∀ i, AddCommMonoid (t i)] [∀ i, Module R₂ (t i)]
  (f : Π i, s i →ₛₗ[σ₁₂] t i)

/-- `PiTensorProduct.map` for semilinear maps, from
`Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean` (Mathlib a7bad5ae).

Let `sᵢ` and `tᵢ` be families of `R`- and `R₂`-modules, respectively.
Let `f` be a family of `σ₁₂`-semilinear maps between `sᵢ` and `tᵢ`, i.e. `f : Πᵢ sᵢ → tᵢ`,
then there is an induced map `⨂ᵢ sᵢ → ⨂ᵢ tᵢ` by `⨂ aᵢ ↦ ⨂ fᵢ aᵢ`. -/
def mapₛₗ : (⨂[R] i, s i) →ₛₗ[σ₁₂] ⨂[R₂] i, t i :=
  liftₛₗ <| (tprod R₂).compLinearMap f

/-- From `Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean` (Mathlib a7bad5ae), as
`map_tprod`. -/
@[simp] lemma mapₛₗ_tprod (x : Π i, s i) :
    mapₛₗ f (tprod R x) = tprod R₂ fun i ↦ f i (x i) :=
  liftₛₗ.tprod _

end map

/-- Bridge (not upstream): for `σ = RingHom.id R` the backported semilinear `liftₛₗ` is the
project Mathlib's linear `PiTensorProduct.lift`. -/
theorem liftₛₗ_eq_lift {M : Type*} [AddCommMonoid M] [Module R M]
    (φ : (Π i, s i) →ₘₗ[R] M) : liftₛₗ φ = lift φ :=
  extₛₗ (MultilinearMap.ext fun x ↦ by simp)

/-- Bridge (not upstream): for `σ = RingHom.id R` the backported semilinear `mapₛₗ` is the
project Mathlib's linear `PiTensorProduct.map`. -/
@[simp]
theorem mapₛₗ_eq_map {t : ι → Type*} [∀ i, AddCommMonoid (t i)] [∀ i, Module R (t i)]
    (f : Π i, s i →ₗ[R] t i) : mapₛₗ f = map f :=
  extₛₗ (MultilinearMap.ext fun x ↦ by simp)

end PiTensorProduct
