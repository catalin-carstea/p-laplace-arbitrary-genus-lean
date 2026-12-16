import WolffBoundedOverlapWkp
import WolffSemiclassicalBallCover
import WolffPlanarSobolev

noncomputable section

set_option maxHeartbeats 6100000
set_option synthInstance.maxHeartbeats 195000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

def ballOpens (q : E) (r : ℝ) : Opens E := ⟨ball q r, isOpen_ball⟩

private theorem semiclassicalWkpNormSq_restrictL_le {U V : Opens E} (hUV : U ≤ V)
    (h : ℝ) (k : ℕ) (u : AffineSobolevSpace V k) :
    semiclassicalWkpNormSq h k (Wkp.restrictL hUV k u) ≤ semiclassicalWkpNormSq h k u := by
  classical
  have hg : ∀ᵐ x ∂(volume : Measure E).restrict V,
    (Finset.univ.filter (fun _ : Unit => x ∈ U)).card ≤ 1 :=
    Eventually.of_forall fun x => (Finset.card_filter_le _ _).trans (by simp)
  have hw := sum_semiclassicalWkpNormSq_restrictL_le_of_card_le
    (fun _ : Unit => U) (fun _ => hUV) 1 hg h k u
  simpa using hw

/-- A common doubled-ball margin gives a uniform H⁴ cover estimate on
moving windows. The bounded-overlap constant is chosen before the
protected compact set, chart domains and wavelength. -/
theorem exists_chart_H4_of_uniform_ball_estimate_of_margin :
    ∃ N : ℕ, ∀ {Ω V : Opens E} {K : Set E} {δ h : ℝ},
      IsCompact K → (Ω : Set E) ⊆ K →
      (∀ q ∈ K, closedBall q δ ⊆ V) → 0 < h → 2 * h ≤ δ →
      ∀ (C : ℝ), 0 ≤ C →
      ∀ (w : AffineSobolevSpace V 0) (F : AffineSobolevSpace V 2),
      (∀ q ∈ K, ∀ hq : ballOpens q (2 * h) ≤ V,
        ∃ z : AffineSobolevSpace (ballOpens q h) 4,
          (Wkp.value 4 z : E → ℝ) =ᵐ[(volume : Measure E).restrict (ballOpens q h)]
            Wkp.value 0 w ∧
          semiclassicalWkpNormSq h 4 z ≤ C *
            (semiclassicalWkpNormSq h 0 (Wkp.restrictL hq 0 w) +
              h ^ 4 * semiclassicalWkpNormSq h 2 (Wkp.restrictL hq 2 F))) →
      ∃ z : AffineSobolevSpace Ω 4,
        (Wkp.value 4 z : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] Wkp.value 0 w ∧
        semiclassicalWkpNormSq h 4 z ≤ C * (N : ℝ) *
          (semiclassicalWkpNormSq h 0 w + h ^ 4 * semiclassicalWkpNormSq h 2 F) := by
  classical
  obtain ⟨N, hNet⟩ := @exists_uniform_boundedMultiplicity_ballCover E _ _ _ 4
  refine ⟨N, ?_⟩
  intro Ω V K δ h hK hΩK hMargin hh hh₀ C hC w F hLocal
  obtain ⟨S, hSK, hCover, hMultiplicity⟩ := hNet hK (h / 2) (by positivity)
  have hCover' : K ⊆ ⋃ c ∈ S, ball c h := by
    simpa only [show 2 * (h / 2) = h by ring] using hCover
  have hMultiplicity' (x : E) : (S.filter (fun c => x ∈ ball c (2 * h))).card ≤ N := by
    simpa only [show 4 * (h / 2) = 2 * h by ring] using hMultiplicity x
  let U (i : S) : Opens E := Ω ⊓ ballOpens i h
  let D (i : S) : Opens E := ballOpens i (2 * h)
  have hDV (i : S) : D i ≤ V := by
    intro x hx
    exact hMargin i (hSK i.prop) (ball_subset_closedBall (ball_subset_ball hh₀ hx))
  have hSup : (⨆ i, U i) = Ω := by
    apply le_antisymm
    · exact iSup_le fun i => inf_le_left
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hCover' (hΩK hx))
      change x ∈ (↑(⨆ i, U i) : Set E)
      rw [Opens.coe_iSup]
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx, hxi⟩
  have hu (i : S) := hLocal i (hSK i.prop) (hDV i)
  choose y hy hyN using hu
  let z (i : S) := Wkp.restrictL (inf_le_right : U i ≤ ballOpens i h) 4 (y i)
  have hz (i : S) :
      (Wkp.value 4 (z i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (U i)] Wkp.value 0 w :=
    (Wkp.value_restrictL_ae (inf_le_right : U i ≤ ballOpens i h) 4 (y i)).trans
      ((hy i).filter_mono (ae_mono (Measure.restrict_mono_set _ (inf_le_right : U i ≤ ballOpens i h))))
  obtain ⟨u, hu, huN⟩ := exists_Wkp_of_finiteCover_semiclassical U hSup h 4 z hz
  refine ⟨u, hu, huN.trans ?_⟩
  have hDcard (x : E) : (Finset.univ.filter (fun i : S => x ∈ D i)).card ≤ N := by
    have hMap : (Finset.univ.filter (fun i : S => x ∈ D i)).map (Function.Embedding.subtype _) =
        S.filter (fun c => x ∈ ball c (2 * h)) := by
      ext c
      simp [D, ballOpens, and_comm]
    rw [← Finset.card_map (Function.Embedding.subtype _), hMap]
    exact hMultiplicity' x
  have hW := sum_semiclassicalWkpNormSq_restrictL_le_of_card_le D hDV N
    (Eventually.of_forall hDcard) h 0 w
  have hF := sum_semiclassicalWkpNormSq_restrictL_le_of_card_le D hDV N
    (Eventually.of_forall hDcard) h 2 F
  calc
    _ ≤ ∑ i, semiclassicalWkpNormSq h 4 (y i) := Finset.sum_le_sum fun i _ =>
      semiclassicalWkpNormSq_restrictL_le (inf_le_right : U i ≤ ballOpens i h) h 4 (y i)
    _ ≤ ∑ i, C * (semiclassicalWkpNormSq h 0 (Wkp.restrictL (hDV i) 0 w) +
        h ^ 4 * semiclassicalWkpNormSq h 2 (Wkp.restrictL (hDV i) 2 F)) :=
      Finset.sum_le_sum fun i _ => hyN i
    _ = C * ((∑ i, semiclassicalWkpNormSq h 0 (Wkp.restrictL (hDV i) 0 w)) +
        h ^ 4 * ∑ i, semiclassicalWkpNormSq h 2 (Wkp.restrictL (hDV i) 2 F)) := by
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    _ ≤ C * ((N : ℝ) * semiclassicalWkpNormSq h 0 w +
        h ^ 4 * ((N : ℝ) * semiclassicalWkpNormSq h 2 F)) :=
      mul_le_mul_of_nonneg_left (add_le_add hW (mul_le_mul_of_nonneg_left hF (by positivity))) hC
    _ = _ := by ring


/-- A uniform local estimate on balls of radius h with data on the doubled
balls yields a fixed-chart squared semiclassical estimate. The constants
are independent of the number of balls and the scale. -/
theorem exists_fixedChart_H4_of_uniform_ball_estimate
    {Ω V : Opens E} {K : Set E} (hK : IsCompact K)
    (hΩK : (Ω : Set E) ⊆ K) (hKV : K ⊆ (V : Set E)) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ N : ℕ, ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ (C : ℝ), 0 ≤ C →
      ∀ (w : AffineSobolevSpace V 0) (F : AffineSobolevSpace V 2),
      (∀ q ∈ K, ∀ hq : ballOpens q (2 * h) ≤ V,
        ∃ z : AffineSobolevSpace (ballOpens q h) 4,
          (Wkp.value 4 z : E → ℝ) =ᵐ[(volume : Measure E).restrict (ballOpens q h)]
            Wkp.value 0 w ∧
          semiclassicalWkpNormSq h 4 z ≤ C *
            (semiclassicalWkpNormSq h 0 (Wkp.restrictL hq 0 w) +
              h ^ 4 * semiclassicalWkpNormSq h 2 (Wkp.restrictL hq 2 F))) →
      ∃ z : AffineSobolevSpace Ω 4,
        (Wkp.value 4 z : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] Wkp.value 0 w ∧
        semiclassicalWkpNormSq h 4 z ≤ C * (N : ℝ) *
          (semiclassicalWkpNormSq h 0 w + h ^ 4 * semiclassicalWkpNormSq h 2 F) := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open V.isOpen hKV
  obtain ⟨N, hCover⟩ := exists_chart_H4_of_uniform_ball_estimate_of_margin
  have hMargin (q : E) (hq : q ∈ K) : closedBall q δ ⊆ V :=
    (closedBall_subset_cthickening hq δ).trans hδV
  refine ⟨δ / 2, half_pos hδ, N, ?_⟩
  intro h hh hh₀
  exact hCover hK hΩK hMargin hh (by linarith)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_fixedChart_H4_of_uniform_ball_estimate

#print axioms PLaplaceGenus.Wolff.exists_chart_H4_of_uniform_ball_estimate_of_margin
