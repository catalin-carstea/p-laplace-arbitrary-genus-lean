import GNRungeUnion

/-!
# Holomorphic restrictions form an algebra

* `IsHolomorphicFun.mul`: products of holomorphic functions are holomorphic.
* `mul_mem_holRestrict`: `holRestrict Jf K` is closed under multiplication.
-/

noncomputable section
open Set Function Filter Topology TauCeti
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X]
  {Jf : X → EM →L[ℝ] EM}

theorem IsHolomorphicFun.mul {h₁ h₂ : X → ℂ} (h₁h : IsHolomorphicFun Jf h₁)
    (h₂h : IsHolomorphicFun Jf h₂) : IsHolomorphicFun Jf (h₁ * h₂) := by
  refine ⟨(contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (h₁h.1.prodMk_space h₂h.1), fun q v => ?_⟩
  have d₁ : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) h₁ q := (h₁h.1 q).mdifferentiableAt (by simp)
  have d₂ : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) h₂ q := (h₂h.1 q).mdifferentiableAt (by simp)
  have hm := d₁.hasMFDerivAt.mul' d₂.hasMFDerivAt
  have e (w : EM) : cDeriv (I := I₂) (h₁ * h₂) q w =
      h₁ q * cDeriv (I := I₂) h₂ q w + cDeriv (I := I₂) h₁ q w * h₂ q := by
    rw [cDeriv, hm.mfderiv]
    rfl
  rw [e, e, h₁h.2, h₂h.2]
  ring

theorem mul_mem_holRestrict (K : Set X) [CompactSpace K] {f g : C(K, ℂ)}
    (hf : f ∈ holRestrict Jf K) (hg : g ∈ holRestrict Jf K) :
    f * g ∈ holRestrict Jf K := by
  obtain ⟨h₁, hh₁, e₁⟩ := hf
  obtain ⟨h₂, hh₂, e₂⟩ := hg
  exact ⟨h₁ * h₂, hh₁.mul hh₂, fun k => by simp [e₁, e₂]⟩

variable (Jf) in
/-- Restrictions of holomorphic functions to `K` as a real subalgebra of `C(K, ℂ)`. -/
def holRestrictSubalgebra (K : Set X) [CompactSpace K] : Subalgebra ℝ C(K, ℂ) where
  carrier := holRestrict Jf K
  mul_mem' := mul_mem_holRestrict K
  add_mem' := (holRestrict Jf K).add_mem
  algebraMap_mem' r := by
    have := const_mem_holRestrict (Jf := Jf) K (r : ℂ)
    show algebraMap ℝ C(K, ℂ) r ∈ holRestrict Jf K
    convert this using 1
    ext k
    simp [Algebra.algebraMap_eq_smul_one]

theorem holRestrictSubalgebra_toSubmodule (K : Set X) [CompactSpace K] :
    Subalgebra.toSubmodule (holRestrictSubalgebra Jf K) = holRestrict Jf K := rfl

variable (Jf) in
/-- Restrictions of holomorphic functions to `K` as a complex subalgebra of `C(K, ℂ)`. -/
def holRestrictSubalgebraC (K : Set X) [CompactSpace K] : Subalgebra ℂ C(K, ℂ) where
  carrier := holRestrict Jf K
  mul_mem' := mul_mem_holRestrict K
  add_mem' := (holRestrict Jf K).add_mem
  algebraMap_mem' c := by
    have := const_mem_holRestrict (Jf := Jf) K c
    show algebraMap ℂ C(K, ℂ) c ∈ holRestrict Jf K
    convert this using 1
    ext k
    simp [Algebra.algebraMap_eq_smul_one]

theorem smul_mem_holRestrict (K : Set X) [CompactSpace K] (c : ℂ) {f : C(K, ℂ)}
    (hf : f ∈ holRestrict Jf K) : c • f ∈ holRestrict Jf K :=
  (holRestrictSubalgebraC Jf K).smul_mem (show f ∈ holRestrictSubalgebraC Jf K from hf) c

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.IsHolomorphicFun.mul
#print axioms PLaplaceGenus.GNIntegrate.mul_mem_holRestrict
#print axioms PLaplaceGenus.GNIntegrate.holRestrictSubalgebra
#print axioms PLaplaceGenus.GNIntegrate.holRestrictSubalgebraC
#print axioms PLaplaceGenus.GNIntegrate.smul_mem_holRestrict
#print axioms PLaplaceGenus.GNIntegrate.holRestrictSubalgebra_toSubmodule
