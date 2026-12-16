import Proof.InverseChartBallMargin
import Proof.WolffFiniteParametricAdaptedCharts
import Proof.WolffParametricForwardJets
import WolffModulatedDeterminantRatio
import WolffMovingCoordinateChange

noncomputable section

open Filter Function Metric Set Topology TopologicalSpace
open scoped ContDiff NNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {ι : Type*} [Fintype ι]

theorem exists_pos_le_finite (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ r i := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, t ∈ Ioc (0 : ℝ) (r i) :=
    Filter.eventually_all.mpr fun i => mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨r i,hr i,Subset.rfl⟩
  obtain ⟨δ,hδ,hAll⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  exact ⟨δ,hδ,fun i => (hAll ⟨hδ,le_rfl⟩ i).2⟩

/-- Select a single family of actual adapted coordinate changes. Its
forward and inverse jets, both determinant floors and the ball margin
around the moving compact cores are uniform in the wavelength. -/
theorem exists_moving_protectedWindows {p : ℝ} (hp : 1 < p)
    (b θ : ι → ℝ × E → ℝ) (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (hθ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (θ i))
    (L K₀ K₁ : ι → Set E) (U : ι → Opens E)
    (hL : ∀ i, IsCompact (L i)) (hK₀ : ∀ i, IsCompact (K₀ i))
    (hK₁ : ∀ i, IsCompact (K₁ i))
    (h₀ : ∀ i, K₀ i ⊆ U i) (h₁ : ∀ i, (U i : Set E) ⊆ K₁ i)
    (hsupp : ∀ i h, h ∈ Icc (0 : ℝ) 1 → ∀ q ∉ L i, b i (h,q) = 0 ∧ θ i (h,q) = 0) :
    ∃ (ε δ A C d D : ℝ) (F : ℝ → ι → E ≃ₜ E),
      0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ 1 ≤ A ∧ 0 ≤ C ∧ 0 < d ∧ 0 < D ∧
      ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
        (F h i : E → E) = euclideanModulatedAdaptation hp h ((b i).curry h) ((θ i).curry h) ∧
        ContDiff ℝ (⊤ : ℕ∞) (F h i : E → E) ∧
        ContDiff ℝ (⊤ : ℕ∞) ((F h i).symm : E → E) ∧
        (∀ q ∈ K₁ i, d ≤ (fderiv ℝ (F h i : E → E) q).det ∧
          (fderiv ℝ (F h i : E → E) q).det ≤ D ∧
          ‖iteratedFDeriv ℝ 1 (F h i : E → E) q‖ ≤ C ∧
          h * ‖iteratedFDeriv ℝ 2 (F h i : E → E) q‖ ≤ C) ∧
        (∀ x ∈ F h i '' (U i : Set E),
          D⁻¹ ≤ |(fderiv ℝ ((F h i).symm : E → E) x).det| ∧
          ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ A ∧
          h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ A ∧
          h^2 * ‖iteratedFDeriv ℝ 3 ((F h i).symm : E → E) x‖ ≤ A) ∧
        (∀ q ∈ K₀ i, closedBall (F h i q) δ ⊆ F h i '' (U i : Set E)) := by
  classical
  obtain ⟨ε₀,A,hε₀,hε₀₁,hA,F,hF⟩ := exists_finite_bounded_parametricAdaptedHomeomorph hp b θ hb hθ
    L K₁ (fun i => U i) hL hK₁ (fun i => (U i).isOpen) h₁ hsupp
  obtain ⟨C,hC,hFwd⟩ := exists_finite_parametricAdaptation_forwardJets hp b θ hb hθ K₁ hK₁
  choose r di Di hr hd hD hDet using fun i =>
    exists_uniform_parametricAdaptation_det hp (b i) (θ i) (hb i) (hθ i) (hK₁ i)
  obtain ⟨ε₁,hε₁,hεr⟩ := exists_pos_le_finite r hr
  obtain ⟨d,hd',hdi⟩ := exists_pos_le_finite di hd
  let D := 1 + ∑ i, Di i
  have hD' : 0 < D := by
    have hSum : 0 ≤ ∑ i, Di i := Finset.sum_nonneg fun i _ => (hD i).le
    change 0 < 1 + ∑ i, Di i
    linarith
  have hDi (i : ι) : Di i ≤ D :=
    (Finset.single_le_sum (f := Di) (fun j _ => (hD j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  let A' : ℝ≥0 := ⟨A,zero_le_one.trans hA⟩
  have hA' : 1 ≤ A' := hA
  choose δi hδi hBall using fun i =>
    exists_uniform_ball_image_margin (hK₀ i) (U i).isOpen (h₀ i) hA'
  obtain ⟨δ,hδ,hδi'⟩ := exists_pos_le_finite δi hδi
  refine ⟨min ε₀ ε₁,δ,A,C,d,D,F,lt_min hε₀ hε₁,
    (min_le_left ..).trans hε₀₁,hδ,hA,hC,hd',hD',?_⟩
  intro h hh i
  have hh₀ : h ∈ Ioc (0 : ℝ) ε₀ := ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  have hh₁ : h ∈ Ioc (0 : ℝ) 1 := ⟨hh.1,hh₀.2.trans hε₀₁⟩
  have hhi : h ∈ Ioc (0 : ℝ) (r i) := ⟨hh.1,(hh.2.trans (min_le_right ..)).trans (hεr i)⟩
  obtain ⟨hEq,hSmooth,hInv,_,_,hJets⟩ := hF h hh₀ i
  have hForward (q : E) (hq : q ∈ K₁ i) :
      d ≤ (fderiv ℝ (F h i : E → E) q).det ∧ (fderiv ℝ (F h i : E → E) q).det ≤ D ∧
      ‖iteratedFDeriv ℝ 1 (F h i : E → E) q‖ ≤ C ∧
      h * ‖iteratedFDeriv ℝ 2 (F h i : E → E) q‖ ≤ C := by
    rw [hEq]
    obtain ⟨_,hLo,hHi⟩ := hDet i h hhi q hq
    exact ⟨(hdi i).trans hLo,hHi.trans (hDi i),hFwd h hh₁ i q hq⟩
  refine ⟨hEq,hSmooth,hInv,hForward,?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨hLow,hHigh,_,_⟩ := hForward q (h₁ i hq)
    exact ⟨inverseDet_lower_of_forward (F h i) (hSmooth.differentiable (by simp))
      (hInv.differentiable (by simp)) (hd'.trans_le hLow) hHigh,
      hJets _ (mem_image_of_mem _ hq)⟩
  · intro q hq
    refine (closedBall_subset_closedBall (hδi' i)).trans (hBall i (F h i) (fun x hx => ?_) q hq)
    refine ⟨hInv.differentiable (by simp) _,?_⟩
    change ‖fderiv ℝ ((F h i).symm : E → E) x‖ ≤ A
    rw [← norm_iteratedFDeriv_one]
    exact (hJets x hx).1

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_moving_protectedWindows
