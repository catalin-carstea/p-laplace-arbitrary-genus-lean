import WolffOffCriticalC3

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Function Set MeasureTheory TopologicalSpace TauCeti Metric Matrix
open scoped ENNReal Topology ContDiff Distributions Gradient Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The compact smooth tests on a smaller open region retain their
physical integral after extension to the solving region. -/
theorem weightedChartTests_restrict {p : ℝ} {Ω V : Opens E} (hle : V ≤ Ω)
    (A : E → Mat₂) (f : E → ℝ)
    (hWeak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ f x)))) = 0) :
    ∀ φ : 𝓓(V, ℝ), ∫ x in (V : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ f x)))) = 0 := by
  intro φ
  let ψ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hle⟩
  let F (x : E) := fderiv ℝ (φ : E → ℝ) x (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ f x))))
  have hz (x : E) (hx : x ∉ (V : Set E)) : F x = 0 := by
    unfold F
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (φ.tsupport_subset h)), zero_apply]
  change (∫ x in (V : Set E), F x) = 0
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hz).trans
    ((setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E))
      (fun x hx => hz x (fun h => hx (hle h)))).symm.trans (hWeak ψ))

/-- The unresolved regularity input is one additional finite derivative
for the actual weighted p-flux on an open noncritical set. The checked C³
endpoint furnishes the base case. -/
def WeightedChartOffCriticalStep (p : ℝ) : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (V : Opens E) (A : E → Mat₂) (f : E → ℝ),
    ContDiffOn ℝ ∞ A V → (∀ x ∈ V, (A x).PosDef) →
    ContDiffOn ℝ n f V → (∀ x ∈ V, ∇ f x ≠ 0) →
    (∀ φ : 𝓓(V, ℝ), ∫ x in (V : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ f x)))) = 0) →
    ContDiffOn ℝ (n + 1 : ℕ) f V

/-- Bootstrap the literal chart representative to smoothness on its
whole noncritical open set using the additional finite-order step. -/
theorem contDiffOn_infty_offCritical_of_weightedChartTests
    {p : ℝ} (hp : 1 < p) (step : WeightedChartOffCriticalStep p)
    {Ω : Opens E} {A : E → Mat₂} (hA : ContDiffOn ℝ ∞ A Ω)
    (hPos : ∀ x ∈ Ω, (A x).PosDef) {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    (hWeak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ f x)))) = 0) :
    ContDiffOn ℝ ∞ f ((Ω : Set E) ∩ {x | ∇ f x ≠ 0}) := by
  have hGrad : ContinuousOn (∇ f) Ω := (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  let V : Opens E := ⟨(Ω : Set E) ∩ {x | ∇ f x ≠ 0},
    hGrad.isOpen_inter_preimage Ω.isOpen isOpen_compl_singleton⟩
  have hV : V ≤ Ω := inter_subset_left
  have hBase : ContDiffOn ℝ 3 f V :=
    contDiffOn_three_offCritical_of_weightedChartTests hp (hA.of_le (by simp)) hPos hf (fun t => hWeak t)
  have hWeakV := weightedChartTests_restrict hV A f (fun t => hWeak t)
  have hAll (n : ℕ) : ContDiffOn ℝ ((n + 3 : ℕ) : ℕ∞ω) f V := by
    induction n with
    | zero => exact hBase
    | succ n ih =>
      rw [Nat.succ_add]
      exact step (n + 3) (by omega) V A f
        (hA.mono hV) (fun x hx => hPos x (hV hx)) ih (fun _ hx => hx.2) (fun t => hWeakV t)
  apply contDiffOn_infty.mpr
  intro n
  exact (hAll n).of_le (by exact_mod_cast Nat.le_add_right n 3)

#print axioms weightedChartTests_restrict
#print axioms contDiffOn_infty_offCritical_of_weightedChartTests
end PLaplaceGenus.Wolff
