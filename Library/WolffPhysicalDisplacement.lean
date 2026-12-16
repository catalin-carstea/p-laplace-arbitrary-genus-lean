import WolffAffineFrameRead
import WolffChartWeightedFlux

noncomputable section
set_option maxHeartbeats 500000
open MeasureTheory Filter Function Set TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Physical relative displacement, with the h-scaled coframe derivative
and the pullback matrix written in coordinates. -/
def physicalRelativeDisplacement {Ω : Opens E} (h : ℝ)
    (c P : (Fin 2 × Fin 2) → E → ℝ) (r : ChartH Ω 4) (x : E) : E :=
  ∑ i, (∑ j, P (i,j) x * ((if j = 0 then Wkp.value 4 r x else 0) +
    h * ∑ m, c (j,m) x * chartDirectionalRead 3 (chartAxis m) r x)) • chartAxis i

/-- The normalized physical displacement and the exact affine graph
construction give the same measurable local vector. -/
theorem chartRelativeDisplacement_read_affine
    {U V Ω : Opens E} (hV : V ≤ Ω) {h : ℝ} (q : E) (hh : 0 < h)
    (hImage : affineDilation q h '' (U : Set E) = V)
    (c P : (Fin 2 × Fin 2) → E → ℝ) {C K : ℝ}
    (B : ChartMultipliers U 3 (Fin 2 × Fin 2) C)
    (transposed : ChartMultipliers U 3 (Fin 2 × Fin 2) K)
    (hc : ∀ ij x, B.coefficient ij x = c ij (affineDilation q h x))
    (hP : ∀ ij x, transposed.coefficient ij x = P ij (affineDilation q h x))
    (u : ChartH Ω 4) (r : ChartH U 4)
    (hr : AffineWkpRead (affineDilation q h) h 4 (Wkp.restrictL hV 4 u) r) :
    h3CoordinateRead (EuclideanSpace.basisFun (Fin 2) ℝ)
        (chartRelativeDisplacement B transposed r) =ᵐ[(volume : Measure E).restrict U]
      physicalRelativeDisplacement h c P u ∘ affineDilation q h := by
  have hVal : (Wkp.value 4 r : E → ℝ) =ᵐ[(volume : Measure E).restrict U]
      (Wkp.value 4 u : E → ℝ) ∘ affineDilation q h :=
    hr.value.trans (eventuallyEq_comp_affineDilation_cover q h hh.ne' hImage
      (Wkp.value_restrictL_ae hV 4 u))
  have hDir (j : Fin 2) :
      chartDirectionalRead 3 (chartAxis j) r =ᵐ[(volume : Measure E).restrict U]
        fun x => h * chartDirectionalRead 3 (chartAxis j) u (affineDilation q h x) := by
    have hg := hr.chartDirectionalRead_ae (chartAxis j)
    have hd := eventuallyEq_comp_affineDilation_cover q h hh.ne' hImage
      (chartDirectionalRead_restrictL_ae hV 3 (chartAxis j) u)
    filter_upwards [hg, hd] with x hx hy
    rw [hx]
    exact congrArg (h * ·) hy
  have hR (i : Fin 2) := chartRelativeDisplacement_value_ae B transposed r i
  filter_upwards [hVal, ae_all_iff.mpr hDir, ae_all_iff.mpr hR] with x hx hdx hrx
  simp only [h3CoordinateRead, physicalRelativeDisplacement, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  rw [hrx]
  apply Finset.sum_congr rfl
  intro j _
  simp only [hP, hc, hdx, hx, Function.comp_apply, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- Component of the common physical weighted radial flux difference. -/
def physicalWeightedFluxDifference {Ω : Opens E} (h p : ℝ) (a : E → E)
    (c P G : (Fin 2 × Fin 2) → E → ℝ) (r s : ChartH Ω 4) (i : Fin 2) (x : E) : ℝ :=
  ∑ j, G (i,j) x * (nonlinearRemainder (radialPFlux p) (a x)
      (physicalRelativeDisplacement h c P r x) -
    nonlinearRemainder (radialPFlux p) (a x)
      (physicalRelativeDisplacement h c P s x)) j

#print axioms chartRelativeDisplacement_read_affine
end PLaplaceGenus.Wolff

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- One coordinate of the weighted local graph is the pullback of the
same physical weighted-flux readout, with its exact local quadratic bound. -/
theorem exists_chart_weightedFlux_component_pullback
    {U V Ω : Opens E} (q : E) {h : ℝ} (hh : 0 < h)
    (hImage : affineDilation q h '' (U : Set E) = V) (hV : V ≤ Ω)
    {J P₀ G₀ p A δ C : ℝ} (hJ : 0 ≤ J) (hP₀ : 0 ≤ P₀) (hG₀ : 0 ≤ G₀) (hC : 0 ≤ C)
    (B : ChartMultipliers U 3 (Fin 2 × Fin 2) J)
    (transposed : ChartMultipliers U 3 (Fin 2 × Fin 2) P₀)
    (weighted : ChartMultipliers U 3 (Fin 2 × Fin 2) G₀)
    {c P G : (Fin 2 × Fin 2) → E → ℝ}
    (hB : ∀ i x, B.coefficient i x = c i (affineDilation q h x))
    (hP : ∀ i x, transposed.coefficient i x = P i (affineDilation q h x))
    (hG : ∀ i x, weighted.coefficient i x = G i (affineDilation q h x))
    (hRad : ChartRadialBound U p A δ C) (a : E → E)
    (ha : ContDiff ℝ (⊤ : ℕ∞) (a ∘ affineDilation q h))
    (hA : ∀ x ∈ U, (1 / 2 : ℝ) ≤ ‖a (affineDilation q h x)‖ ∧
      ‖a (affineDilation q h x)‖ ≤ 2 ∧ ‖iteratedFDeriv ℝ 1 (a ∘ affineDilation q h) x‖ ≤ A)
    (hjet : ∀ n ∈ ({2,3} : Set ℕ),
      MemLp (iteratedFDeriv ℝ n (a ∘ affineDilation q h)) 2 ((volume : Measure E).restrict U) ∧
      lpNorm (iteratedFDeriv ℝ n (a ∘ affineDilation q h)) 2 ((volume : Measure E).restrict U) ≤ A)
    (r s : ChartH Ω 4) (u v : ChartH U 4)
    (hu : AffineWkpRead (affineDilation q h) h 4 (Wkp.restrictL hV 4 r) u)
    (hv : AffineWkpRead (affineDilation q h) h 4 (Wkp.restrictL hV 4 s) v)
    (hu₀ : ‖u‖ ≤ δ / (2 * P₀ * (1 + 2 * J) + 1))
    (hv₀ : ‖v‖ ≤ δ / (2 * P₀ * (1 + 2 * J) + 1)) (i : Fin 2) :
    ∃ w : ChartH U 3,
      (Wkp.value 3 w : E → ℝ) =ᵐ[(volume : Measure E).restrict U]
        physicalWeightedFluxDifference h p a c P G r s i ∘ affineDilation q h ∧
      ‖w‖ ≤ (2 * G₀ * C * (2 * P₀ * (1 + 2 * J)) ^ 2) * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  obtain ⟨W, hW, hn⟩ := exists_chart_weightedFlux_difference
    hJ hP₀ hG₀ hC B transposed weighted hRad (a ∘ affineDilation q h) ha hA hjet u v hu₀ hv₀
  have hR := chartRelativeDisplacement_read_affine hV q hh hImage c P B transposed hB hP r u hu
  have hS := chartRelativeDisplacement_read_affine hV q hh hImage c P B transposed hB hP s v hv
  refine ⟨W i, ?_, (norm_le_pi_norm W i).trans hn⟩
  filter_upwards [hW i, hR, hS] with x hx hr' hs'
  rw [hx]
  simp only [physicalWeightedFluxDifference, Function.comp_apply, hG, hr', hs', EuclideanSpace.basisFun_repr]

#print axioms exists_chart_weightedFlux_component_pullback
end PLaplaceGenus.Wolff
