import HalfSpaceMollifiedConvergence
import LocalH2TranslationConvergence
open MeasureTheory Set TauCeti TopologicalSpace Filter
open scoped ENNReal Topology
namespace PLaplaceGenus

/-- Half-space W²,² functions admit globally smooth representatives densely in
canonical graph norm, with no boundary condition. -/
theorem halfSpace_dense_global_smooth (a : ℝ) :
    Dense {u : Wkp (volume : Measure MollifierNormalPlane) (normalHalfSpace (E := ℝ) a) 2 2 |
      ∃ f : MollifierNormalPlane → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
        Wkp.value 2 u =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) a)] f} := by
  intro u
  let s : Set (Wkp (volume : Measure MollifierNormalPlane) (normalHalfSpace (E := ℝ) a) 2 2) :=
    {u | ∃ f : MollifierNormalPlane → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
        Wkp.value 2 u =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) a)] f}
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht : ∀ n, 0 < t n := fun n => by dsimp [t]; positivity
  let h : ℕ → MollifierNormalPlane := fun n => WithLp.toLp 2 (t n, (0 : ℝ))
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh0 : Tendsto h atTop (𝓝 0) := by
    have := ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.tendsto (0, 0)).comp
      (ht0.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ))))
    change Tendsto h atTop (𝓝 (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))))
    exact this
  have htrans := translateH2_tendsto (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) h
    (fun n => halfSpace_inward_maps a (t n) (ht n).le) hh0 u
  apply isClosed_closure.mem_of_tendsto htrans
  filter_upwards [] with n
  let phi : ℕ → ContDiffBump (0 : MollifierNormalPlane) := fun j =>
    ⟨(t n / ((j : ℝ) + 1)) / 2, t n / ((j : ℝ) + 1),
      by positivity, half_lt_self (by positivity)⟩
  have hphi : Tendsto (fun j => (phi j).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0)).const_mul (t n)
    simpa [phi, div_eq_mul_inv] using this
  have hbound : ∀ j, (phi j).rOut ≤ t n := by
    intro j
    dsimp [phi]
    exact div_le_self (ht n).le (by have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
  choose v hv hg hH using fun j => halfSpace_exists_mollified_graph a (t n) u (phi j) (hbound j)
  have hlimit := halfSpace_mollified_graph_tendsto a (t n) (ht n).le u phi hphi v hv hg hH
  apply mem_closure_of_tendsto hlimit
  filter_upwards [] with j
  refine ⟨fun x => Wkp.smoothField (phi j) (Wkp.value 2 u) (x + h n), ?_, hv j⟩
  exact (Wkp.contDiff_smoothField (phi j) (Wkp.value 2 u)).comp (contDiff_id.add contDiff_const)

/-- Sequential form convenient for extending a bounded operator from smooth data. -/
theorem halfSpace_exists_global_smooth_approximation (a : ℝ)
    (u : Wkp (volume : Measure MollifierNormalPlane) (normalHalfSpace (E := ℝ) a) 2 2) :
    ∃ (v : ℕ → Wkp (volume : Measure MollifierNormalPlane) (normalHalfSpace (E := ℝ) a) 2 2)
      (f : ℕ → MollifierNormalPlane → ℝ),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
      (∀ n, Wkp.value 2 (v n) =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) a)] f n) ∧
      Tendsto v atTop (𝓝 u) := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (halfSpace_dense_global_smooth a u)
  choose f hf hae using hv
  exact ⟨v, f, hf, hae, hlim⟩

#print axioms halfSpace_exists_global_smooth_approximation
#print axioms halfSpace_dense_global_smooth
end PLaplaceGenus
