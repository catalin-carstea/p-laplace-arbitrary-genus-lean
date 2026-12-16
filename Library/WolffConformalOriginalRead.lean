import WolffConformalNeighborhood
import WolffStrongTraceSeed
import SurfaceSmoothInteriorInverseChart

noncomputable section

set_option maxHeartbeats 6600000
set_option backward.isDefEq.respectTransparency false

open Filter Function Matrix Set Topology TopologicalSpace TauCeti
open scoped ContDiff Gradient Manifold Matrix

namespace PLaplaceGenus.SurfaceExtension

open Wolff RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- Read the fixed ambient solution in the original surface charts. -/
theorem Data.originalConformalRead_of_ambient
    (d : Data M) (p : ℝ)
    (U : Opens d.Space) (hU : range d.inclusion ⊆ U)
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ)
   
    (σ logFactor : U → ℝ)
    (W : Opens d.Space) (hWU : W ≤ U) (u : W → ℝ) (hW : range d.inclusion ⊆ W)
    (hu : ContMDiff IA IR ∞ u) (hNZ : ∀ y, mfderiv IA IR u y ≠ 0)
    (hStrong :
      let l (y : W) : U := ⟨y.val,hWU y.property⟩
      ∀ (O : Opens E) (r : E → W), ContMDiffOn IA IA ∞ r O →
        let P (q : E) := euclideanJacobian (fderiv ℝ (κ ∘ l ∘ r) q)
        (∀ q ∈ O, 0 < (P q).det) →
        let G (q : E) := Real.exp (2 * logFactor (l (r q))) • ((P q)ᵀ * P q)
        ∀ q ∈ O, coordinateDivergence (fun z => WithLp.toLp 2
          (σ (l (r z)) • fluxVector p (G z) (WithLp.ofLp (gradient (u ∘ r) z)))) q = 0)
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (g : SurfaceMetricInCharts c) :
    let jU (x : M) : U := ⟨d.inclusion x,hU (mem_range_self x)⟩
    let K := κ ∘ jU
    let σM := σ ∘ jU
    (∀ i q, q ∈ (c i).domain → 0 < (surfaceDevelopingJacobian K (c i) q).det) →
    (∀ i q, q ∈ (c i).domain →
      let P₀ := surfaceDevelopingJacobian K (c i) q
      g.coeff i q = Real.exp (2 * logFactor (jU ((c i).coordinates.symm q))) • (P₀ᵀ * P₀)) →
    let j (x : M) : W := ⟨d.inclusion x,hW (mem_range_self x)⟩
    let f := u ∘ j
    ContMDiff HS IR ∞ f ∧ (∀ x, mfderiv HS IR f x ≠ 0) ∧
      ∀ i q, q ∈ (c i).domain → coordinateDivergence
        (weightedSurfaceChartFlux c p g σM (surfaceChartCovector f ∘ c) i) q = 0 := by
  intro jU K σM hP hG j f
  let l (y : W) : U := ⟨y.val,hWU y.property⟩
  have hj : ContMDiff HS IA ∞ j :=
    fun x => ((ContMDiffAt.subtypeVal_comp_iff W j x).mp d.smooth_inclusion.contMDiffAt).contMDiffWithinAt
  have hUmap : ContMDiff HS IA ∞ jU :=
    fun x => ((ContMDiffAt.subtypeVal_comp_iff U jU x).mp d.smooth_inclusion.contMDiffAt).contMDiffWithinAt
  have hK : ContMDiff HS IA ∞ K := hκ.comp hUmap
  have hf : ContMDiff HS IR ∞ f := hu.comp hj
  have hdf (x : M) : mfderiv HS IR f x ≠ 0 := by
    have hJ : Injective (mfderiv HS IA j x) := by
      have hLift := mfderiv_comp x
        ((contMDiff_subtype_val : ContMDiff IA IA ∞ (Subtype.val : W → d.Space)).mdifferentiableAt (by simp))
        (hj.mdifferentiableAt (by simp))
      change mfderiv HS IA d.inclusion x = _ at hLift
      intro v w hvw
      apply d.inclusion_mfderiv_injective x
      rw [hLift]
      exact congrArg (mfderiv IA IA (Subtype.val : W → d.Space) (j x)) hvw
    intro hzero
    have hChain := mfderiv_comp x (hu.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
    change mfderiv HS IR f x = _ at hChain
    have hSurj := LinearMap.injective_iff_surjective.1 hJ
    apply hNZ (j x)
    ext w
    obtain ⟨v,rfl⟩ := hSurj w
    exact DFunLike.congr_fun (hChain.symm.trans hzero) v
  refine ⟨hf,hdf,?_⟩
  intro i q hq
  let r := j ∘ (c i).coordinates.symm
  let Q (z : E) := euclideanJacobian (fderiv ℝ (κ ∘ l ∘ r) z)
  let B (z : E) := Real.exp (2 * logFactor (l (r z))) • ((Q z)ᵀ * Q z)
  have hMap : κ ∘ l ∘ r = K ∘ (c i).coordinates.symm := rfl
  have hQ (z : E) (hz : z ∈ (c i).domain) : Q z = surfaceDevelopingJacobian K (c i) z := by
    exact (congrArg (fun a : E → E => euclideanJacobian (fderiv ℝ a z)) hMap).trans
      (surfaceDevelopingJacobian_eq_fderiv K hK (c i) (hc i) hz).symm
  have hr : ContMDiffOn IA IA ∞ r (c i).domain :=
    hj.comp_contMDiffOn ((c i).contMDiffOn_coordinates_symm_domain (hc i))
  let F (z : E) := WithLp.toLp 2
    (σ (l (r z)) • fluxVector p (B z) (WithLp.ofLp (gradient (u ∘ r) z)))
  have hF : EqOn (weightedSurfaceChartFlux c p g σM (surfaceChartCovector f ∘ c) i) F (c i).domain := by
    intro z hz
    have hB : g.coeff i z = B z := by
      have hPoint : l (r z) = jU ((c i).coordinates.symm z) := Subtype.ext rfl
      unfold B
      rw [hPoint, hQ z hz]
      exact hG i z hz
    have hv : surfaceChartCovector f (c i) z = WithLp.ofLp (gradient (u ∘ r) z) :=
      ((c i).ofLp_gradient_coordinateWeight_eq_surfaceChartCovector (hc i) hf hz).symm
    change WithLp.toLp 2 (σ (l (r z)) • fluxVector p (g.coeff i z) (surfaceChartCovector f (c i) z)) = F z
    rw [hB,hv]
  have hNear := hF.eventuallyEq_of_mem ((c i).domain.isOpen.mem_nhds hq)
  have hDiv : coordinateDivergence (weightedSurfaceChartFlux c p g σM (surfaceChartCovector f ∘ c) i) q =
      coordinateDivergence F q := by
    simp only [coordinateDivergence_eq_sum]
    apply Finset.sum_congr rfl
    intro k _
    have he :
        (fun z => weightedSurfaceChartFlux c p g σM (surfaceChartCovector f ∘ c) i z k) =ᶠ[𝓝 q]
          (fun z => F z k) :=
      hNear.mono fun z hz => congrArg (fun a : E => a k) hz
    rw [he.fderiv_eq]
  have hQpos (z : E) (hz : z ∈ (c i).domain) : 0 < (Q z).det := by
    rw [hQ z hz]
    exact hP i z hz
  exact hDiv.trans (hStrong (c i).domain r hr hQpos q hq)

/-- The ambient noncritical solution induces the same smooth potential
on the original surface, with its exact weighted chart divergence. -/
theorem Data.exists_noncritical_originalConformalRead_of_signedCarrier
    (d : Data M) {p : ℝ} (hp : 1 < p)
    (U : Opens d.Space) (hU : range d.inclusion ⊆ U)
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ)
   
    (σ logFactor : U → ℝ)
    (hSol : d.SignedCarrierSolution p U κ (fun y => σ y * Real.exp ((2-p) * logFactor y)))
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (g : SurfaceMetricInCharts c) :
    let jU (x : M) : U := ⟨d.inclusion x,hU (mem_range_self x)⟩
    let K := κ ∘ jU
    let σM := σ ∘ jU
    (∀ i q, q ∈ (c i).domain → 0 < (surfaceDevelopingJacobian K (c i) q).det) →
    (∀ i q, q ∈ (c i).domain →
      let P₀ := surfaceDevelopingJacobian K (c i) q
      g.coeff i q = Real.exp (2 * logFactor (jU ((c i).coordinates.symm q))) • (P₀ᵀ * P₀)) →
    ∃ f : M → ℝ, ContMDiff HS IR ∞ f ∧ (∀ x, mfderiv HS IR f x ≠ 0) ∧
      ∀ i q, q ∈ (c i).domain → coordinateDivergence
        (weightedSurfaceChartFlux c p g σM (surfaceChartCovector f ∘ c) i) q = 0 := by
  intro jU K σM hP hG
  obtain ⟨W,hWU,u,hW,hu,hNZ,hStrong⟩ :=
    d.exists_noncritical_conformalNeighborhood_of_signedCarrier hp U κ σ logFactor hSol
  exact ⟨_,d.originalConformalRead_of_ambient p U hU κ hκ σ logFactor W hWU u hW hu hNZ
    hStrong c hc g hP hG⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_noncritical_originalConformalRead_of_signedCarrier

#print axioms PLaplaceGenus.SurfaceExtension.Data.originalConformalRead_of_ambient
