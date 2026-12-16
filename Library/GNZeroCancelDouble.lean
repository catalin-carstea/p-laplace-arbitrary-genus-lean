import GNZeroCancel
import GNComplexAtlasOpens

/-!
# Gunning–Narasimhan E3, input T on the punctured double

* `hasCRCoords_opens`: on an open subset of a smooth surface with a smooth almost complex
  structure `J` (`J² = -1`), the restrictions of the Cauchy–Riemann charts
  (`ComplexAtlas.exists_crChart`) are Cauchy–Riemann coordinates for `J`.
* `GNChain.hasCRCoords_doubleJ`: the punctured double has Cauchy–Riemann coordinates for
  `doubleJ b J`.
* `GNChain.zeroCancellationPremise_of_divisorFunction`: on the punctured double, input **T**
  (`ZeroCancellationPremise (doubleJ b J)`) follows from smooth divisor functions
  (`DivisorFunctionPremise (doubleJ b J)`).
* `GNChain.p3_of_I1_I2_divisorFunction`: **P3** from I1, I2 and smooth divisor functions.
-/

noncomputable section
open Set Function Filter Topology TauCeti TopologicalSpace
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNZeroCancel

open GNNonvanishing

section Opens

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace EM Y] [IsManifold I₂ ∞ Y]

/-- Restrictions of Cauchy–Riemann charts to an open subset are Cauchy–Riemann coordinates. -/
theorem hasCRCoords_opens
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Y ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ x v, J x (J x v) = -v) (U : Opens Y) :
    HasCRCoords (fun q : U => (J q.val : EM →L[ℝ] EM)) := by
  intro q
  obtain ⟨e, hq, he⟩ := ComplexAtlas.exists_crChart J hJ q.val
  have hne : Nonempty U := ⟨q⟩
  set e' : OpenPartialHomeomorph U ℂ := e.subtypeRestr hne
  have hsrc : ∀ x : U, x ∈ e'.source ↔ x.val ∈ e.source := fun x => by
    simp [e']
  have happ : ∀ x : U, e' x = e x.val := fun x => rfl
  have hfun : (e' : U → ℂ) = (fun x : U => e x.val) := rfl
  -- smoothness of the restriction
  have hsm : ∀ x : U, x.val ∈ e.source → ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (e' : U → ℂ) x := by
    intro x hx
    rw [hfun]
    exact contMDiffAt_subtype_iff.mpr (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx))
  -- the inverse, read in `Y`
  have hsymm : ∀ w ∈ e'.target, (e'.symm w).val = e.symm w := by
    intro w hw
    have h1 : e'.symm w ∈ e'.source := e'.map_target hw
    have h2 : e' (e'.symm w) = w := e'.right_inv hw
    rw [happ] at h2
    have h3 := e.left_inv ((hsrc _).mp h1)
    rw [h2] at h3
    exact h3.symm
  refine ⟨e', (hsrc q).mpr hq, ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    exact (hsm x ((hsrc x).mp hx)).contMDiffWithinAt
  · intro z hz
    have hz' : z ∈ e.target := e.subtypeRestr_target_subset hne hz
    have hY : ContMDiffAt 𝓘(ℝ, ℂ) I₂ ∞ e.symm z :=
      he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hz')
    have hval : ContMDiffAt 𝓘(ℝ, ℂ) I₂ ∞ (Subtype.val ∘ e'.symm) z :=
      hY.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (e'.open_target.mem_nhds hz)
        fun w hw => hsymm w hw)
    exact ((ContMDiffAt.subtypeVal_comp_iff U e'.symm z).mp hval).contMDiffWithinAt
  · intro x hx v
    have hxe : x.val ∈ e.source := (hsrc x).mp hx
    have hdY : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) e x.val :=
      (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hxe)).mdifferentiableAt (by simp)
    have hD : ∀ w : EM, cDeriv (I := I₂) (e' : U → ℂ) x w = ComplexAtlas.crDeriv e x.val w := by
      intro w
      have hcomp := mfderiv_comp (I := I₂) (I' := I₂) (I'' := 𝓘(ℝ, ℂ)) x hdY
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      have hv : (mfderiv I₂ I₂ (Subtype.val : U → Y) x : EM →L[ℝ] EM) w = w := by
        rw [TauCeti.Manifold.mfderiv_subtype_val]; rfl
      unfold cDeriv
      rw [hfun]
      change mfderiv I₂ 𝓘(ℝ, ℂ) ((e : Y → ℂ) ∘ Subtype.val) x w = _
      rw [hcomp]
      change (mfderiv I₂ 𝓘(ℝ, ℂ) e x.val : EM →L[ℝ] ℂ)
        ((mfderiv I₂ I₂ (Subtype.val : U → Y) x : EM →L[ℝ] EM) w) = _
      rw [hv]
      rfl
    rw [hD, hD]
    exact he.cr x.val hxe v

end Opens

namespace GNChain

open SurfaceDouble SurfaceExtension GNIntegrate.GNChain

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- The punctured double has Cauchy–Riemann coordinates for `doubleJ b J`. -/
theorem hasCRCoords_doubleJ (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) :
    HasCRCoords (doubleJ b J) :=
  hasCRCoords_opens J hJ (Punctured d b)

/-- **T on the punctured double from smooth divisor functions.** -/
theorem zeroCancellationPremise_of_divisorFunction (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (hD : DivisorFunctionPremise (doubleJ b J)) :
    ZeroCancellationPremise (doubleJ b J) :=
  GNZeroCancel.zeroCancellationPremise_of_divisorFunction (hasCRCoords_doubleJ d b J hJ) hD

/-- **P3 from I1, I2 and smooth divisor functions** on the punctured double. -/
theorem p3_of_I1_I2_divisorFunction (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v)
    (h1 : DbarFrameSolvable (doubleJ b J)) (h2 : HolOneFormZerosCompact (doubleJ b J))
    (hD : DivisorFunctionPremise (doubleJ b J)) :
    P3 d b J :=
  GNNonvanishing.GNChain.p3_of_I1_I2_T d b J hJ h1 h2
    (zeroCancellationPremise_of_divisorFunction d b J hJ hD)

end GNChain

end PLaplaceGenus.GNIntegrate.GNZeroCancel

#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.hasCRCoords_opens
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.GNChain.hasCRCoords_doubleJ
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.GNChain.zeroCancellationPremise_of_divisorFunction
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.GNChain.p3_of_I1_I2_divisorFunction
