import WolffReferenceDevelopingWindows
import WolffPreparedProfileData
import WolffMovingProtectedWindows

noncomputable section

open Function Metric Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold NNReal

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2

variable {M ι P : Type*} [TopologicalSpace M] [Fintype ι]

/-- A single adapted map works on the two protected chart families.
The ball around each moving core stays within that family's buffer. -/
theorem exists_preparedHomeomorphs {p : ℝ} (hp : 1 < p)
    {c : ι → RelativelyCompactSurfaceChart M} {e : ι → OpenPartialHomeomorph M E}
    {D₁ D₂ G : Set M}
    (R₁ : ReferenceDevelopingWindows c e D₁ D₂)
    (R₂ : ReferenceDevelopingWindows c e D₂ G)
    {a : M → P} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {N : ℕ}
    (Q : ∀ i, PreparedProfileData hp (e i) (R₁.L₁ i ∪ R₂.L₁ i) a γ J b θ V N) :
    let U (i : ι) := R₁.Vdev i ⊔ R₂.Vdev i
    let K (i : ι) := R₁.L₁ i ∪ R₂.L₁ i
    ∃ (ε δ A C d D : ℝ) (F : ℝ → ι → E ≃ₜ E),
      0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ 1 ≤ A ∧ 0 ≤ C ∧ 0 < d ∧ 0 < D ∧
      ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
        (F h i : E → E) =
          euclideanModulatedAdaptation hp h ((Q i).B.curry h) ((Q i).Θ.curry h) ∧
        ContDiff ℝ (⊤ : ℕ∞) (F h i : E → E) ∧
        ContDiff ℝ (⊤ : ℕ∞) ((F h i).symm : E → E) ∧
        (∀ q ∈ K i, d ≤ (fderiv ℝ (F h i : E → E) q).det ∧
          (fderiv ℝ (F h i : E → E) q).det ≤ D ∧
          ‖iteratedFDeriv ℝ 1 (F h i : E → E) q‖ ≤ C ∧
          h * ‖iteratedFDeriv ℝ 2 (F h i : E → E) q‖ ≤ C) ∧
        (∀ x ∈ F h i '' (U i : Set E),
          D⁻¹ ≤ |(fderiv ℝ ((F h i).symm : E → E) x).det| ∧
          ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ A ∧
          h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ A ∧
          h^2 * ‖iteratedFDeriv ℝ 3 ((F h i).symm : E → E) x‖ ≤ A) ∧
        (∀ q ∈ R₁.L₀ i, closedBall (F h i q) δ ⊆ F h i '' (R₁.Vdev i : Set E)) ∧
        (∀ q ∈ R₂.L₀ i, closedBall (F h i q) δ ⊆ F h i '' (R₂.Vdev i : Set E)) := by
  intro U K
  have hK (i : ι) : IsCompact (K i) :=
    (R₁.developing_buffers i).2.1.union (R₂.developing_buffers i).2.1
  have hU (i : ι) : (U i : Set E) ⊆ K i :=
    union_subset_union (R₁.developing_buffers i).2.2.2.2.1 (R₂.developing_buffers i).2.2.2.2.1
  obtain ⟨ε,_,A,C,d,D,F,hε,hε₁,_,hA,hC,hd,hD,hData⟩ := exists_moving_protectedWindows hp
    (fun i => (Q i).B) (fun i => (Q i).Θ) (fun i => (Q i).smooth_B) (fun i => (Q i).smooth_Θ)
    (fun i => (Q i).support) (fun _ => ∅) K U (fun i => (Q i).compact_support)
    (fun _ => isCompact_empty) hK (fun _ => empty_subset _) hU
    (fun i h _ q hq => (Q i).zero_off_support h q hq)
  let A' : ℝ≥0 := ⟨A,zero_le_one.trans hA⟩
  have hA' : 1 ≤ A' := hA
  choose r₁ hr₁ hBall₁ using fun i => exists_uniform_ball_image_margin (R₁.developing_buffers i).1
    (R₁.Vdev i).isOpen (R₁.developing_buffers i).2.2.2.1 hA'
  choose r₂ hr₂ hBall₂ using fun i => exists_uniform_ball_image_margin (R₂.developing_buffers i).1
    (R₂.Vdev i).isOpen (R₂.developing_buffers i).2.2.2.1 hA'
  obtain ⟨δ₁,hδ₁,hSub₁⟩ := exists_pos_le_finite r₁ hr₁
  obtain ⟨δ₂,hδ₂,hSub₂⟩ := exists_pos_le_finite r₂ hr₂
  refine ⟨ε,min δ₁ δ₂,A,C,d,D,F,hε,hε₁,lt_min hδ₁ hδ₂,hA,hC,hd,hD,fun h hh i => ?_⟩
  obtain ⟨hEq,hSmooth,hInv,hFwd,hJet,_⟩ := hData h hh i
  have hJ (q : E) (hq : q ∈ F h i '' (U i : Set E)) :
      DifferentiableAt ℝ ((F h i).symm : E → E) q ∧
        ‖fderiv ℝ ((F h i).symm : E → E) q‖₊ ≤ A' := by
    refine ⟨hInv.differentiable (by simp) q,?_⟩
    change ‖fderiv ℝ ((F h i).symm : E → E) q‖ ≤ A
    rw [← norm_iteratedFDeriv_one]
    exact (hJet q hq).2.1
  refine ⟨hEq,hSmooth,hInv,hFwd,hJet,?_,?_⟩
  · intro q hq
    exact (closedBall_subset_closedBall ((min_le_left ..).trans (hSub₁ i))).trans
      (hBall₁ i (F h i) (fun z hz => hJ z (image_mono subset_union_left hz)) q hq)
  · intro q hq
    exact (closedBall_subset_closedBall ((min_le_right ..).trans (hSub₂ i))).trans
      (hBall₂ i (F h i) (fun z hz => hJ z (image_mono subset_union_right hz)) q hq)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_preparedHomeomorphs
