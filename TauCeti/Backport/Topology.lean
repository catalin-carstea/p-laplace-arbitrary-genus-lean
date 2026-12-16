-- Backport of topology declarations that exist in Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727
-- (the Mathlib pinned by Tau Ceti 66dd4d8; Apache-2.0) but not in the project's Mathlib 2ddf59c8.
-- Definitions and statements are copied from the cited Mathlib files; proofs are adapted.
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

@[expose] public section

namespace Homeomorph

variable {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]

/-- From `Mathlib/Topology/Homeomorph/Defs.lean` (Mathlib a7bad5ae).
Reinterpret a homeomorphism `α ≃ₜ β` as a continuous map `C(α, β)`. -/
def toContinuousMap (f : α ≃ₜ β) : C(α, β) := .ofClass f

/-- From `Mathlib/Topology/Homeomorph/Defs.lean` (Mathlib a7bad5ae). -/
@[simp]
lemma coe_toContinuousMap (f : α ≃ₜ β) : ⇑f.toContinuousMap = f := rfl

/-- From `Mathlib/Topology/ContinuousMap/Basic.lean` (Mathlib a7bad5ae). -/
@[simp]
theorem toContinuousMap_refl : (Homeomorph.refl α).toContinuousMap = ContinuousMap.id α :=
  rfl

/-- From `Mathlib/Topology/ContinuousMap/Basic.lean` (Mathlib a7bad5ae). -/
@[simp]
theorem toContinuousMap_trans (f : α ≃ₜ β) (g : β ≃ₜ γ) :
    (f.trans g).toContinuousMap = g.toContinuousMap.comp f.toContinuousMap :=
  rfl

-- `symm_comp_toContinuousMap` and `toContinuousMap_comp_symm` already exist in Mathlib 2ddf59c8
-- (stated with the coercion `ContinuousMap.ofClass`, which is the body of `toContinuousMap`).

end Homeomorph

namespace ContinuousLinearEquiv

variable {R₁ : Type*} {R₂ : Type*} [Semiring R₁] [Semiring R₂]
  {σ₁₂ : R₁ →+* R₂} {σ₂₁ : R₂ →+* R₁} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
  {M₁ : Type*} [TopologicalSpace M₁] [AddCommMonoid M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R₁ M₁] [Module R₂ M₂]

section ofContinuousLinearMap

variable (f₁ : M₁ →SL[σ₁₂] M₂) (f₂ : M₂ →SL[σ₂₁] M₁)

/-- From `Mathlib/Topology/Algebra/Module/Equiv/Basic.lean` (Mathlib a7bad5ae).
If a continuous linear map has a continuous inverse, then it is a continuous linear equivalence.
This is the continuous version of `LinearEquiv.ofLinearMap`. -/
def ofContinuousLinearMap (h₁ : f₁ ∘SL f₂ = .id R₂ M₂) (h₂ : f₂ ∘SL f₁ = .id R₁ M₁) :
    M₁ ≃SL[σ₁₂] M₂ where
  toLinearEquiv := .ofLinearMap f₁ f₂ congr($h₁) congr($h₂)
  continuous_toFun := f₁.continuous
  continuous_invFun := f₂.continuous

@[simp]
theorem coe_ofContinuousLinearMap (h₁ h₂) : ⇑(ofContinuousLinearMap f₁ f₂ h₁ h₂) = f₁ := rfl

/-- The inverse of `ofContinuousLinearMap` is obtained by swapping the order of its parameters. -/
@[simp]
theorem symm_ofContinuousLinearMap (h₁ h₂) :
    (ofContinuousLinearMap f₁ f₂ h₁ h₂).symm = ofContinuousLinearMap f₂ f₁ h₂ h₁ :=
  rfl

@[simp]
theorem toContinuousLinearMap_ofContinuousLinearMap (h₁ h₂) :
    ofContinuousLinearMap f₁ f₂ h₁ h₂ = f₁ :=
  rfl

@[simp]
theorem toLinearEquiv_ofContinuousLinearMap (h₁ h₂) :
    (ofContinuousLinearMap f₁ f₂ h₁ h₂ : M₁ ≃ₛₗ[σ₁₂] M₂) =
      .ofLinearMap f₁ f₂ ((f₁ ∘SL f₂).coe_inj.mpr h₁) ((f₂ ∘SL f₁).coe_inj.mpr h₂) := rfl

end ofContinuousLinearMap

end ContinuousLinearEquiv
