import ReconstructionRegularityReduction
import WeightedChartPFluxDerivative

/-!
# Reconstruction, task 2: the noncritical bootstrap for an abstract flux

`ReconstructionRegularityReduction` reduces the background regularity premise to the gradient
Hölder premise and the planar noncritical bootstrap premise
`ReconstructionNoncriticalChartBootstrapPremise p`, which is stated for the weighted planar
`p`-flux `pChartFlux p (weightedPChartMatrix p s G)`. This module removes everything specific to
the `p`-Laplace equation from that premise.

* `ReconstructionQuasilinearChartRegularityPremise` : the same statement for an arbitrary flux
  `P(q, ξ)` which is smooth on `K × U` for an open set `U` of covectors containing the gradient
  values, with `D_ξ P(q, ξ)` positive definite there. This is the manuscript's argument from
  "We give the additional regularity argument on a patch where `du` does not vanish" to "This
  proves smoothness wherever `du ≠ 0`", with `P` abstract. Its proof uses only the general
  linear theory (difference quotients, interior and boundary Schauder estimates for divergence
  form equations, Gilbarg–Trudinger Chapter 8, the implicit function theorem for the normal
  derivative, and Schauder estimates for the nondivergence equation, Chapter 6). It is not yet
  proved.
* The structure conditions for the weighted `p`-flux are proved here
  (the manuscript's first paragraph of the proof of `prop:reg`, "For `ξ ≠ 0`,
  `D_ξ P(q, ξ)[η]·η = b^{(p-2)/2}(ηᵀAη + (p-2)(ηᵀAξ)²/b)` … bounds the bracket below by
  `min(1, p-1) ηᵀAη`"), with `U = {ξ ≠ 0}`:
  - `rr_contDiffOn_weightedFlux` : `(q, ξ) ↦ pChartFlux p (weightedPChartMatrix p (s q) (G q)) ξ`
    is `C^∞` where `G` and `s > 0` are smooth, `G` is positive definite and `ξ ≠ 0`;
  - `rr_weightedFlux_fderiv_pos` : its `ξ`-derivative is positive definite at `ξ ≠ 0`, through
    `pChartFlux_weightedPChartMatrix`, `hasFDerivAt_fluxVector` and `conductivity_posDef`.
* `reconstructionNoncriticalChartBootstrapPremise_of_quasilinear` : the abstract premise gives the
  `p`-specific one for every `p`.
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace Metric
open scoped Manifold ENNReal NNReal ContDiff Topology

namespace PLaplaceGenus

/-- **Quasilinear noncritical chart regularity premise** (the noncritical upgrade of `prop:reg`
for an abstract flux; ours by the assignment, not yet proved; its proof needs only general linear
Schauder theory). On the closed patch `K = closedBall q₀ r ∩ {0 ≤ q 0}` with open part
`O = ball q₀ r ∩ {0 < q 0}`: let the flux `P` be `C^∞` on `K × U` for an open set `U` of
covectors, with `D_ξ P(q, ξ)` positive definite for `q ∈ K`, `ξ ∈ U`; let `u` be continuous on
`K` and differentiable on `O` with gradient `v`, where `v` is `β`-Hölder on `K` with values in
`U`; let `u` agree on the flat face with a function `ψ` smooth on `K`; and let `P(q, v(q))` be
weakly divergence free against every smooth test supported in `O`. Then `u` is `C^∞` within the
closed half plane at `q₀`.

No convexity of `U` is needed: on the compact set `K` the values of `v` stay a positive distance
from the complement of `U`, which is all the difference-quotient argument uses. -/
def ReconstructionQuasilinearChartRegularityPremise : Prop :=
  ∀ (P : ChartPlane → Covector → Covector) (U : Set Covector) (u ψ : ChartPlane → ℝ)
    (v : ChartPlane → Covector) (q₀ : ChartPlane) (r : ℝ) (β K : ℝ≥0),
    0 ≤ q₀ 0 → 0 < r → 0 < β → IsOpen U →
    ContDiffOn ℝ ∞ (fun z : ChartPlane × Covector => P z.1 z.2) (rrClosedPatch q₀ r ×ˢ U) →
    (∀ q ∈ rrClosedPatch q₀ r, ∀ ξ ∈ U, ∀ η : Covector, η ≠ 0 →
      0 < fderiv ℝ (P q) ξ η ⬝ᵥ η) →
    ContinuousOn u (rrClosedPatch q₀ r) →
    (∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q) →
    HolderOnWith K β v (rrClosedPatch q₀ r) →
    (∀ q ∈ rrClosedPatch q₀ r, v q ∈ U) →
    ContDiffOn ℝ ∞ ψ (rrClosedPatch q₀ r) →
    (∀ q ∈ rrClosedPatch q₀ r, q 0 = 0 → u q = ψ q) →
    (∀ φ : ChartPlane → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ rrPatch q₀ r →
      (∫ q in rrPatch q₀ r, fderiv ℝ φ q (WithLp.toLp 2 (P q (v q)))) = 0) →
    ContDiffWithinAt ℝ ∞ u {q | 0 ≤ q 0} q₀

/-- The entries of the inverse of a smooth positive-definite `2 × 2` field are smooth. -/
theorem rr_contDiffOn_inv_entry {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {G : X → Mat₂} (hG : ∀ k l, ContDiffOn ℝ ∞ (fun x => G x k l) S)
    (hGpos : ∀ x ∈ S, (G x).PosDef) (k l : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => (G x)⁻¹ k l) S := by
  have hdet : ContDiffOn ℝ ∞ (fun x => (G x).det) S := by
    simp only [Matrix.det_fin_two]
    exact ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
  have heq : (fun x => (G x)⁻¹ k l) = fun x => ((G x).det)⁻¹ * (G x).adjugate k l := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  refine (hdet.inv fun x hx => (hGpos x hx).det_pos.ne').mul ?_
  rw [show (fun x => (G x).adjugate k l) = fun x => (!![G x 1 1, -G x 0 1; -G x 1 0, G x 0 0] :
    Mat₂) k l from funext fun x => by rw [Matrix.adjugate_fin_two]]
  fin_cases k <;> fin_cases l
  · simpa using hG 1 1
  · simpa using (hG 0 1).neg
  · simpa using (hG 1 0).neg
  · simpa using hG 0 0

/-- **Smoothness of the weighted `p`-flux** away from `ξ = 0`, jointly in all variables. -/
theorem rr_contDiffOn_weightedFlux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℝ} (hp : 1 < p) {S : Set X} {G : X → Mat₂} {s : X → ℝ} {ξ : X → Covector}
    (hG : ∀ k l, ContDiffOn ℝ ∞ (fun x => G x k l) S) (hGpos : ∀ x ∈ S, (G x).PosDef)
    (hs : ContDiffOn ℝ ∞ s S) (hspos : ∀ x ∈ S, 0 < s x)
    (hξ : ∀ i, ContDiffOn ℝ ∞ (fun x => ξ x i) S) (hξ0 : ∀ x ∈ S, ξ x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => pChartFlux p (weightedPChartMatrix p (s x) (G x)) (ξ x)) S := by
  have hinv := rr_contDiffOn_inv_entry hG hGpos
  have hdet : ContDiffOn ℝ ∞ (fun x => (G x).det) S := by
    simp only [Matrix.det_fin_two]
    exact ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
  have hQ : ContDiffOn ℝ ∞ (fun x => ξ x ⬝ᵥ (G x)⁻¹ *ᵥ ξ x) S := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two]
    exact ((hξ 0).mul (((hinv 0 0).mul (hξ 0)).add ((hinv 0 1).mul (hξ 1)))).add
      ((hξ 1).mul (((hinv 1 0).mul (hξ 0)).add ((hinv 1 1).mul (hξ 1))))
  have hW (i : Fin 2) : ContDiffOn ℝ ∞ (fun x => ((G x)⁻¹ *ᵥ ξ x) i) S := by
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    exact ((hinv i 0).mul (hξ 0)).add ((hinv i 1).mul (hξ 1))
  have hpow : ContDiffOn ℝ ∞ (fun x => (ξ x ⬝ᵥ (G x)⁻¹ *ᵥ ξ x) ^ ((p - 2) / 2)) S :=
    hQ.rpow_const_of_ne fun x hx => ((hGpos x hx).inv.dotProduct_mulVec_pos (hξ0 x hx)).ne'
  have hsq : ContDiffOn ℝ ∞ (fun x => Real.sqrt (G x).det) S :=
    hdet.sqrt fun x hx => (hGpos x hx).det_pos.ne'
  have hΦ : ContDiffOn ℝ ∞ (fun x => (s x * (Real.sqrt (G x).det *
      (ξ x ⬝ᵥ (G x)⁻¹ *ᵥ ξ x) ^ ((p - 2) / 2))) • ((G x)⁻¹ *ᵥ ξ x)) S :=
    contDiffOn_pi.mpr fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (hs.mul (hsq.mul hpow)).mul (hW i)
  refine hΦ.congr fun x hx => ?_
  rw [pChartFlux_weightedPChartMatrix hp (hspos x hx) (hGpos x hx), fluxVector, smul_smul]
  rfl

/-- **Ellipticity of the weighted `p`-flux** at a noncritical covector: the `ξ`-derivative is
positive definite (manuscript: the bracket is bounded below by `min(1, p-1) ηᵀAη`). -/
theorem rr_weightedFlux_fderiv_pos {p : ℝ} (hp : 1 < p) {s : ℝ} (hs : 0 < s) {G : Mat₂}
    (hG : G.PosDef) {ξ η : Covector} (hξ : ξ ≠ 0) (hη : η ≠ 0) :
    0 < fderiv ℝ (fun ζ => pChartFlux p (weightedPChartMatrix p s G) ζ) ξ η ⬝ᵥ η := by
  have hfun : (fun ζ => pChartFlux p (weightedPChartMatrix p s G) ζ) =
      fun ζ => s • fluxVector p G ζ :=
    funext fun ζ => pChartFlux_weightedPChartMatrix hp hs hG ζ
  have hD : HasFDerivAt (fun ζ => s • fluxVector p G ζ)
      (s • (conductivity p G ξ).mulVecLin.toContinuousLinearMap) ξ :=
    (hasFDerivAt_fluxVector p hG hξ).const_smul s
  rw [hfun, hD.fderiv]
  have hC := (conductivity_posDef hp hG hξ).dotProduct_mulVec_pos hη
  simp only [smul_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, smul_dotProduct, smul_eq_mul, star_trivial] at hC ⊢
  rw [dotProduct_comm]
  exact mul_pos hs hC

/-- The abstract quasilinear premise gives the `p`-specific noncritical chart bootstrap premise,
with `U = {ξ ≠ 0}`. -/
theorem reconstructionNoncriticalChartBootstrapPremise_of_quasilinear {p : ℝ}
    (h : ReconstructionQuasilinearChartRegularityPremise) :
    ReconstructionNoncriticalChartBootstrapPremise p := by
  intro hp G s u ψ v q₀ r β K hq₀ hr hβ hG hGpos hs hspos hu hdu hhol hv0 hψ hface hweak
  refine h (fun q ξ => pChartFlux p (weightedPChartMatrix p (s q) (G q)) ξ) {ξ | ξ ≠ 0} u ψ v
    q₀ r β K hq₀ hr hβ isOpen_ne ?_ ?_ hu hdu hhol hv0 hψ hface hweak
  · refine rr_contDiffOn_weightedFlux hp (S := rrClosedPatch q₀ r ×ˢ {ξ : Covector | ξ ≠ 0})
      (G := fun z => G z.1) (s := fun z => s z.1) (ξ := fun z => z.2)
      (fun k l => (hG k l).comp contDiffOn_fst fun z hz => hz.1) (fun z hz => hGpos z.1 hz.1)
      (hs.comp contDiffOn_fst fun z hz => hz.1) (fun z hz => hspos z.1 hz.1)
      (fun i => contDiffOn_pi.mp contDiffOn_snd i) (fun z hz => hz.2)
  · intro q hq ξ hξ η hη
    exact rr_weightedFlux_fderiv_pos hp (hspos q hq) (hGpos q hq) hξ hη

end PLaplaceGenus

#print axioms PLaplaceGenus.rr_contDiffOn_inv_entry
#print axioms PLaplaceGenus.rr_contDiffOn_weightedFlux
#print axioms PLaplaceGenus.rr_weightedFlux_fderiv_pos
#print axioms PLaplaceGenus.reconstructionNoncriticalChartBootstrapPremise_of_quasilinear
