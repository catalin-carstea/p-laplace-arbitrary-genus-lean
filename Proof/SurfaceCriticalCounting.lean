import Proof.CriticalIndexModel
import Mathlib.Topology.DiscreteSubset

noncomputable section

open Set Metric Finset unitInterval

namespace PLaplaceGenus

/-- The zero set of a continuous field on a compact space is finite
when each zero is isolated. -/
theorem finite_criticalSet_of_isolated {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace E] [T1Space E] [Zero E]
    {field : X → E} (hf : Continuous field)
    (hiso : ∀ x, field x = 0 → ∃ U : Set X,
      IsOpen U ∧ U ∩ field ⁻¹' {0} = {x}) :
    (field ⁻¹' ({0} : Set E)).Finite := by
  apply ((isClosed_singleton.preimage hf).isCompact).finite
  exact isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => hiso x hx

/-- The positively oriented coordinate circle at radius r, viewed
inside the punctured closed disk of radius R. -/
def puncturedDiskCircle {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (t : I) :
    {q : ℂ | ‖q‖ ≤ R ∧ q ≠ 0} :=
  ⟨r • ((circleTurn 1 t : Circle) : ℂ), by
    refine ⟨?_, smul_ne_zero hr.ne' (circleTurn 1 t).coe_ne_zero⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, Circle.norm_coe, mul_one]
    exact hrR⟩

theorem continuous_puncturedDiskCircle {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    Continuous (puncturedDiskCircle hr hrR) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp (circleTurn 1).continuous).const_smul r

/-- Read a continuous circle direction field on the positive circle
at any admissible radius. -/
def puncturedDiskDirectionLoop {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (F : C({q : ℂ | ‖q‖ ≤ R ∧ q ≠ 0}, Circle)) :
    Path (F (puncturedDiskCircle hr hrR 0)) (F (puncturedDiskCircle hr hrR 0)) :=
  ⟨⟨fun t => F (puncturedDiskCircle hr hrR t),
      F.continuous.comp (continuous_puncturedDiskCircle hr hrR)⟩,
    rfl, by
      apply congrArg F
      apply Subtype.ext
      simp only [puncturedDiskCircle, Path.source, Path.target]⟩

/-- The local index of an isolated zero is independent of the radius
used in the coordinate disk. -/
theorem puncturedDiskDirectionLoop_winding_eq {R r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrR : r ≤ R) (hsR : s ≤ R)
    (F : C({q : ℂ | ‖q‖ ≤ R ∧ q ≠ 0}, Circle)) :
    circleWinding (puncturedDiskDirectionLoop hr hrR F) =
      circleWinding (puncturedDiskDirectionLoop hs hsR F) := by
  let ρ (v : I) := (1 - (v : ℝ)) * r + (v : ℝ) * s
  have hv₀ (v : I) : 0 < ρ v := by
    have h := convex_Ioi (0 : ℝ) hr hs (sub_nonneg.mpr v.property.2) v.property.1
      (sub_add_cancel 1 (v : ℝ))
    exact h
  have hvR (v : I) : ρ v ≤ R := by
    have h := convex_Iic R hrR hsR (sub_nonneg.mpr v.property.2) v.property.1
      (sub_add_cancel 1 (v : ℝ))
    exact h
  let W (v : I × I) := puncturedDiskCircle (hv₀ v.1) (hvR v.1) v.2
  have hW : Continuous W := by
    apply Continuous.subtype_mk
    change Continuous (fun v : I × I => ρ v.1 • ((circleTurn 1 v.2 : Circle) : ℂ))
    have hρ : Continuous (fun v : I × I => ρ v.1) := by dsimp [ρ]; fun_prop
    exact hρ.smul (continuous_subtype_val.comp ((circleTurn 1).continuous.comp continuous_snd))
  let H : C(I × I, Circle) := ⟨fun v => F (W v), F.continuous.comp hW⟩
  apply circleWinding_free_homotopy _ _ H
  · intro t
    change F (W (0, t)) = F (puncturedDiskCircle hr hrR t)
    apply congrArg F
    apply Subtype.ext
    simp [W, ρ, puncturedDiskCircle]
  · intro t
    change F (W (1, t)) = F (puncturedDiskCircle hs hsR t)
    apply congrArg F
    apply Subtype.ext
    simp [W, ρ, puncturedDiskCircle]
  · intro v
    change F (W (v, 0)) = F (W (v, 1))
    apply congrArg F
    apply Subtype.ext
    simp only [W, puncturedDiskCircle, Path.source, Path.target]

/-- Positive multiplicities have zero total exactly when the critical set
is empty. This is the arithmetic step in both the winding maximum and the
transfer of noncriticality. -/
theorem multiplicities_empty_of_sum_zero {Z : Type*} (S : Finset Z) (m : Z → ℤ)
    (hpos : ∀ z ∈ S, 0 < m z) (hsum : ∑ z ∈ S, m z = 0) :
    S = ∅ := by
  classical
  by_contra h
  have he := Finset.nonempty_iff_ne_empty.mpr h
  have hp := Finset.sum_pos (fun z hz => hpos z hz) he
  exact hp.ne' hsum

/-- A signed index count and a noncritical voltage give the attained
winding maximum and characterize every maximizing voltage. -/
theorem exists_winding_maximizer_of_indexCount {F Z : Type*}
    (wind : F → ℤ) (χ : ℤ) (critical : F → Finset Z) (m : F → Z → ℤ)
    (hpos : ∀ f z, z ∈ critical f → 0 < m f z)
    (hcount : ∀ f, wind f = -χ - ∑ z ∈ critical f, m f z)
    (f₀ : F) (hf₀ : critical f₀ = ∅) :
    wind f₀ = -χ ∧ (∀ f, wind f ≤ wind f₀) ∧
      ∀ f, wind f = wind f₀ ↔ critical f = ∅ := by
  have h₀ : wind f₀ = -χ := by rw [hcount, hf₀, sum_empty, sub_zero]
  refine ⟨h₀, fun f => ?_, fun f => ?_⟩
  · rw [h₀, hcount f]
    exact sub_le_self _ (sum_nonneg (fun z hz => (hpos f z hz).le))
  · constructor
    · intro he
      apply multiplicities_empty_of_sum_zero (critical f) (m f) (hpos f)
      rw [hcount f, h₀] at he
      exact sub_eq_self.mp he
    · intro he
      rw [hcount f, h₀, he, sum_empty, sub_zero]

#print axioms finite_criticalSet_of_isolated
#print axioms puncturedDiskDirectionLoop_winding_eq
#print axioms exists_winding_maximizer_of_indexCount

end PLaplaceGenus
