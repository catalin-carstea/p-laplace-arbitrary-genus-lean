import Proof.Glue.G17ECPremises
import Proof.Glue.G17ECCore
import Proof.Glue.G17ECOrient
import Proof.Glue.G17ECMeasure
import Proof.Glue.G17ECUniq
import Proof.Glue.G17ECWiReparam

/-!
# Theorem 1.7: premise P3 (`EndpointPremise17`) from the four geometric premises

`endpointPremise17_of_premises` proves `Decompose17.EndpointPremise17` from
`CoOrient17`, `BoundaryMeasure17`, `CurrentUniqueness17` and `Reparam17` (G17ECPremises):

1. the exponent `p = ENNReal.ofReal r`;
2. the boundary measure `μ` of the curves (`BoundaryMeasure17`), with Borel structure;
3. the orientation lift `l` of the positive preferred phase `k = φ ∘ jU`
   (`exists_surfaceOrientationLift_of_positivePreferred`);
4. the rooted canonical endpoint (`G17ECEndpoint`) in the chart family `c''` it chooses;
5. co-orientation of `c''` with `c` (`CoOrient17`), the clauses from
   `analyticClauses_of_canonical` (G17ECCore).
-/

noncomputable section

open Set Filter Function MeasureTheory TopologicalSpace TauCeti Bundle
open scoped Manifold ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

namespace PLaplaceGenus.EndpointClauses17

open RelativelyCompactSurfaceChart Transport17 SurfaceExtension

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IB" => 𝓡 1

set_option backward.isDefEq.respectTransparency false in
/-- **Premise P3** from the four geometric premises. -/
theorem endpointPremise17_of_premises (hCo : CoOrient17) (hMeas : BoundaryMeasure17)
    (hUn : CurrentUniqueness17) (hRe : Reparam17) : Decompose17.EndpointPremise17 := by
  intro M ι _ _ _ _ _ _ _ c hc horient hcover hbd p _ hp hpTop g σ hσ hσpos κ _ γ hγ
    hγperiodic hγboundary hγinj hγcover hγpositive dens hdens hdensperiodic hdenspos d U hU φ
    logFactor hφ hImm hlog hk hRef hMetric hPref
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, p = ENNReal.ofReal r := ⟨p.toReal, (ENNReal.ofReal_toReal hpTop).symm⟩
  have hr : 1 < r := ENNReal.one_lt_ofReal.mp hp
  have : Nonempty ↥((HS).boundary M) := hbd.to_subtype
  let : MeasurableSpace ↥((HS).boundary M) := borel _
  have : BorelSpace ↥((HS).boundary M) := ⟨rfl⟩
  let : IsManifold IB ∞ ((HS).boundary M) := isManifold_boundary M
  have hyp : CurveHyp c γ dens :=
    ⟨hγ, hγperiodic, hγinj, hγcover, hγpositive, hdens, hdensperiodic, hdenspos⟩
  obtain ⟨μ, hDensity, hμ⟩ := hMeas c hc hcover γ dens hyp hγboundary
  let k : M → EuclideanSpace ℝ (Fin 2) :=
    φ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)
  have hImmk := Decompose17.injective_mfderiv_of_conformal g k _ hMetric
  obtain ⟨l, hl, -, hko⟩ := exists_surfaceOrientationLift_of_positivePreferred k hk hPref
  obtain ⟨s, sB, c'', hc'', ho'', ρ, hρ, finite, e, density, hcov'', ⟨root, hroot⟩, hRef'',
      -, he, heInj, heDis, heCover, hdc, hdpos, -, -, FSeed, hFS, -, -, -, hMax⟩ :=
    d.exists_canonicalMeasuredMaximum_of_conformalPhase_rooted hr g σ hσ hσpos U hU φ hφ hImm
      logFactor hlog k hk rfl hMetric l hl hko hPref μ hDensity
  let := finite
  refine ⟨s ⊕ sB, inferInstance, c'', hc'', ho'', hcov'', ρ, hρ,
    hCo c c'' hc hc'' horient ho'' hcover hcov'' k hk hImmk hRef hRef'', ?_⟩
  exact analyticClauses_of_canonical c'' hc'' ho'' hcov'' root hroot hr g σ hσ hσpos ρ hρ e he
    density hdc hdpos μ FSeed hFS hMax γ hγ hγperiodic hγboundary dens hdens hdensperiodic
    hdenspos hμ (hUn c hc hcover γ dens hyp hγboundary)
    (hRe c hc hcover γ dens hyp hγboundary finite e he heInj heDis heCover)

/-- **Premise P3** (`Decompose17.EndpointPremise17`). -/
theorem endpointPremise17 : Decompose17.EndpointPremise17 :=
  endpointPremise17_of_premises coOrient17 boundaryMeasure17 currentUniqueness17 reparam17

end PLaplaceGenus.EndpointClauses17

#print axioms PLaplaceGenus.EndpointClauses17.endpointPremise17_of_premises
#print axioms PLaplaceGenus.EndpointClauses17.endpointPremise17
