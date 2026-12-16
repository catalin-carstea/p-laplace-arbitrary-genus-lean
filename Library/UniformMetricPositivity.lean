import MetricSupport.Reconstruction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact

noncomputable section
open Filter Matrix Set
open scoped Matrix Topology

namespace PLaplaceGenus

variable {W X : Type*} [TopologicalSpace W] [TopologicalSpace X] [CompactSpace X]

/-- Positive definiteness on a compact chart persists under a jointly
continuous perturbation through symmetric matrices. -/
theorem eventually_posDef_compactMetricFamily (G : W → X → Mat₂) (w₀ : W)
    (hG : Continuous (fun wx : W × X => G wx.1 wx.2))
    (hSymm : ∀ᶠ w in 𝓝 w₀, ∀ x, (G w x).IsHermitian)
    (h₀ : ∀ x, (G w₀ x).PosDef) :
    ∀ᶠ w in 𝓝 w₀, ∀ x, (G w x).PosDef := by
  let q (z : W × X × Covector) := z.2.2 ⬝ᵥ (G z.1 z.2.1 *ᵥ z.2.2)
  have hv (i : Fin 2) : Continuous (fun z : W × X × Covector => z.2.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have hg (i j : Fin 2) : Continuous (fun z : W × X × Covector => G z.1 z.2.1 i j) :=
    ((continuous_apply j).comp ((continuous_apply i).comp hG)).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hq : Continuous q := by
    unfold q dotProduct Matrix.mulVec
    exact continuous_finsetSum _ fun i _ => (hv i).mul
      (continuous_finsetSum _ fun j _ => (hg i j).mul (hv j))
  let T : Set (X × Covector) := univ ×ˢ Metric.sphere 0 1
  have hcT : IsCompact T := isCompact_univ.prod (isCompact_sphere _ _)
  let P : Set (W × X × Covector) := {z | 0 < q z}
  have hoP : IsOpen P := isOpen_lt continuous_const hq
  have hsub : {w₀} ×ˢ T ⊆ P := by
    rintro ⟨w, x, v⟩ ⟨hw, _, hv⟩
    have hw' : w = w₀ := mem_singleton_iff.mp hw
    subst w
    have hvn : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
    have hv0 : v ≠ 0 := by
      intro h
      simp [h] at hvn
    change 0 < q (w₀, x, v)
    simpa only [star_trivial, q] using (h₀ x).dotProduct_mulVec_pos hv0
  obtain ⟨U, V, hU, _, hU₀, hV, hUV⟩ := generalized_tube_lemma isCompact_singleton hcT hoP hsub
  filter_upwards [hU.mem_nhds (hU₀ (mem_singleton w₀)), hSymm] with w hw hHerm x
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (hHerm x)
  intro v hv0
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have huT : (x, u) ∈ T := ⟨mem_univ x, by simpa [Metric.mem_sphere, dist_zero_right] using hu⟩
  have hp : 0 < q (w, x, u) := hUV ⟨hw, hV huT⟩
  have huv : v = ‖v‖ • u := by simp [u, smul_smul, hn.ne']
  rw [star_trivial, huv, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  exact mul_pos hn (mul_pos hn hp)

#print axioms eventually_posDef_compactMetricFamily

end PLaplaceGenus
