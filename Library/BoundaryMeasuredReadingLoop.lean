import BoundaryAngularRadialReadout
import BoundaryCirclePeriod

noncomputable section
set_option maxHeartbeats 1200000
set_option cleanup.letToHave false

open Function Set Topology TauCeti unitInterval
open scoped ContDiff Manifold

namespace PLaplaceGenus

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "HS" => 𝓡∂ 2
local notation "IB" => 𝓘(ℝ,E₁)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]

local instance : IsManifold IB ∞ ((HS).boundary M) := isManifold_boundary M

/-- The actual continuous measured current and the tangential derivative
relative to the fixed positive density give periodic continuous reads. -/
theorem exists_boundaryMeasuredReadingLoop
    (c : ℝ → (HS).boundary M) (hc : ContMDiff IR IB 1 c) (hPer : Periodic c 1)
    (F : M → ℝ) (hF : ContMDiff HS IR 1 F)
    (J : C((HS).boundary M,ℝ)) (density : C(I,ℝ)) (hDensity : ∀ t, 0 < density t) (hDensityEnd : density 0 = density 1) :
    ∃ j d : C(I,ℝ), j 0 = j 1 ∧ d 0 = d 1 ∧
      (∀ t, j t = J (c t)) ∧
      (∀ t, d t = deriv (fun y => F (c y)) t / density t) := by
  let φ (t : ℝ) := F (c t)
  have hIncl : ContMDiff IB HS 1 (Subtype.val : (HS).boundary M → M) :=
    (isImmersion_subtypeVal_boundary (k := 1) M).contMDiff
  have hφ : ContDiff ℝ 1 φ := contMDiff_iff_contDiff.mp (hF.comp (hIncl.comp hc))
  have hEnds : deriv φ 0 = deriv φ 1 := by
    have hφPer : Periodic φ 1 := fun t => congrArg (fun x : (HS).boundary M => F x) (hPer t)
    simpa only [zero_add] using (periodic_boundaryDerivative hφPer (hφ.differentiable one_ne_zero) 0).symm
  let j : C(I,ℝ) := ⟨fun t => J (c t), J.continuous.comp (hc.continuous.comp continuous_subtype_val)⟩
  let d : C(I,ℝ) := ⟨fun t => deriv φ t / density t,
    (hφ.continuous_deriv_one.comp continuous_subtype_val).div
      density.continuous (fun t => (hDensity t).ne')⟩
  have hC : c 0 = c 1 := by simpa only [zero_add] using (hPer 0).symm
  refine ⟨j,d,congrArg J hC,?_,fun _ => rfl,fun _ => rfl⟩
  change deriv φ 0 / density 0 = deriv φ 1 / density 1
  rw [hEnds,hDensityEnd]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_boundaryMeasuredReadingLoop
