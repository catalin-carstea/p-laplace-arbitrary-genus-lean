import IntegratedBregmanCoercivity
import BregmanFlatIntegral
import L2CutoffDensity
import WeightedLpConductivity
import Mathlib.Analysis.InnerProductSpace.PiL2

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace BigOperators

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : ι → Measure X)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

private abbrev FlatChartFields (p : ℝ≥0∞) := ∀ i, Lp Plane p (μ i)

local notation "Fields" => FlatChartFields μ p
local notation "H" => PiLp 2 (fun i => Lp Plane 2 (μ i))

/-- The scaled Bregman integrals for a finite family of flat chart fields. -/
noncomputable def finiteScaledBregman (a b : Fields) (t : ℝ) : ℝ :=
  ∑ i, ∫ x, scaledBregman p.toReal 1 (WithLp.ofLp (a i x)) (WithLp.ofLp (b i x)) t ∂μ i

/-- Affine supports on the chart fields sum to an affine support expressed by
the single inner product of the assembled Hilbert space. -/
theorem finiteScaledBregman_support (hp : 1 < p) (hpTop : p ≠ ⊤) (a b c : Fields) {t : ℝ} (ht : t ≠ 0)
    (U Y Z : H)
    (hpair : ∀ i, ∀ᵐ x ∂μ i,
      ((WithLp.ofLp (b i x)) - WithLp.ofLp (c i x)) ⬝ᵥ
        (t⁻¹ • (fluxVector p.toReal 1 (WithLp.ofLp (a i x) + t • WithLp.ofLp (c i x)) -
          fluxVector p.toReal 1 (WithLp.ofLp (a i x)))) =
        ⟪U i x, Y i x - Z i x⟫_ℝ) :
    finiteScaledBregman μ a c t + 2 * (⟪U, Y⟫_ℝ - ⟪U, Z⟫_ℝ) ≤
      finiteScaledBregman μ a b t := by
  have h (i : ι) := integral_scaledBregman_flat_support hp hpTop (a i) (b i) (c i) ht
    (U i) (Y i) (Z i) (hpair i)
  unfold finiteScaledBregman
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h i

/-- Fixed chart competitors have a limiting conductivity energy over the
same finite family used in the variable-competitor estimate. -/
theorem tendsto_finiteScaledBregman (hp : 1 < p) (hpTop : p ≠ ⊤) (h₂ : 2 < p) (a c : Fields) :
    Tendsto (finiteScaledBregman μ a c) (𝓝[≠] (0 : ℝ))
      (𝓝 (∑ i, ∫ x, (WithLp.ofLp (c i x)) ⬝ᵥ conductivity p.toReal 1
        (WithLp.ofLp (a i x)) *ᵥ (WithLp.ofLp (c i x)) ∂μ i)) := by
  have h (i : ι) :
      Tendsto (fun t : ℝ => ∫ x, scaledBregman p.toReal 1 (WithLp.ofLp (a i x))
        (WithLp.ofLp (c i x)) t ∂μ i) (𝓝[≠] 0)
      (𝓝 (∫ x, (WithLp.ofLp (c i x)) ⬝ᵥ conductivity p.toReal 1
        (WithLp.ofLp (a i x)) *ᵥ (WithLp.ofLp (c i x)) ∂μ i)) :=
    (tendsto_scaled_Lp_energy_superquadratic hp hpTop h₂ (a i) (c i)).congr
      (fun t => (integral_scaledBregman_flat hp hpTop (a i) (c i) t).symm)
  exact tendsto_finsetSum Finset.univ fun i _ => h i

/-- A bounded chart field with its support on a bounded background
annulus separated from zero. -/
def IsSeparatedBackgroundTest {μ : Measure X} (a : X → Plane) (z : Lp Plane 2 μ) : Prop :=
  ∃ δ > 0, ∃ C : ℝ, ∀ᵐ x ∂μ, ‖z x‖ ≤ C ∧ (z x ≠ 0 → δ ≤ ‖a x‖ ∧ ‖a x‖ ≤ C)

omit [Fintype ι] [Fact (1 ≤ p)] in
/-- The separated tests are dense at every finite chart field which
vanishes almost everywhere on its chart's zero background set. -/
theorem mem_closure_separatedBackgroundTests (a : Fields) (z : H)
    (hz : ∀ i, ∀ᵐ x ∂μ i, a i x = 0 → z i x = 0) :
    z ∈ closure {w : H | ∀ i, IsSeparatedBackgroundTest (a i) (w i)} := by
  let S (i : ι) := {v : Lp Plane 2 (μ i) | IsSeparatedBackgroundTest (a i) v}
  have happrox (i : ι) : z i ∈ closure (S i) := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    have hsupp : ∀ᵐ x ∂μ i, z i x ≠ 0 → 0 < ‖a i x‖ := by
      filter_upwards [hz i] with x hx hn
      exact norm_pos_iff.mpr (fun ha => hn (hx ha))
    obtain ⟨g, δ, C, hδ, hg, hsup⟩ := exists_l2_approx_separated_background
      (z i) (Lp.stronglyMeasurable (a i)).norm.measurable hsupp hε
    refine ⟨g, ⟨δ, hδ, C, hsup⟩, ?_⟩
    simpa only [dist_comm (z i) g, dist_eq_norm] using hg
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun i => Lp Plane 2 (μ i))
  have hz' : e z ∈ closure (Set.pi (univ : Set ι) S) :=
    mem_closure_pi.mpr (fun i _ => happrox i)
  have himg : e.symm '' Set.pi (univ : Set ι) S ⊆
      {w : H | ∀ i, IsSeparatedBackgroundTest (a i) (w i)} := by
    rintro w ⟨v, hv, rfl⟩ i
    exact hv i trivial
  apply closure_mono himg
  exact image_closure_subset_closure_image e.symm.continuous ⟨e z, hz', e.symm_apply_apply z⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.finiteScaledBregman_support
#print axioms PLaplaceGenus.tendsto_finiteScaledBregman

#print axioms PLaplaceGenus.mem_closure_separatedBackgroundTests
