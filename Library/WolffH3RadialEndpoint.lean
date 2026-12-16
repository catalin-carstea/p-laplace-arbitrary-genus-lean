module

public import WolffH3PatchJet
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.LinearIsometry
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Euclidean.Plane

public section

noncomputable section
open MeasureTheory Filter Set Metric TopologicalSpace TauCeti
open scoped ENNReal NNReal ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]
local notation "D" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Opens D}
local notation "ν" => Measure.restrict (volume : Measure D) Ω

/-- Local normalized H³ estimate for one scalar radial flux readout.
The constants are uniform over the specified background jet ball. -/
@[expose] def H3RadialLocalEstimate (Ω : Opens D) (b : OrthonormalBasis ι ℝ E)
    (p : ℝ) (read : E →L[ℝ] ℝ) (A : ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ a : D → E, ContDiff ℝ ∞ a →
    (∀ x ∈ Ω, (1 / 2 : ℝ) ≤ ‖a x‖ ∧ ‖a x‖ ≤ 2 ∧ ‖iteratedFDeriv ℝ 1 a x‖ ≤ A) →
    (∀ n ∈ ({2,3} : Set ℕ), MemLp (iteratedFDeriv ℝ n a) 2 ((volume : Measure D).restrict Ω) ∧
      lpNorm (iteratedFDeriv ℝ n a) 2 ((volume : Measure D).restrict Ω) ≤ A) →
    ∀ (u v : ι → Wkp volume Ω 2 3), ‖u‖ ≤ δ → ‖v‖ ≤ δ →
      ∃ Q : Wkp volume Ω 2 3, (Wkp.value 3 Q : D → ℝ) =ᵐ[((volume : Measure D).restrict Ω)] (fun x => read
        (nonlinearRemainder (radialPFlux p) (a x) (h3CoordinateRead b u x) -
          nonlinearRemainder (radialPFlux p) (a x) (h3CoordinateRead b v x))) ∧
      ‖Q‖ ≤ C * (‖u‖ + ‖v‖) * ‖u - v‖

variable [FiniteDimensional ℝ E]

theorem h3_radial_local_estimate_of_model
    (e : D ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)) {L : ℝ≥0}
    (hΩ : (e '' (Ω : Set D)).IsLipschitzDomainWith L)
    (hbd : Bornology.IsBounded (Ω : Set D)) (b : OrthonormalBasis ι ℝ E)
    (p : ℝ) (read : E →L[ℝ] ℝ) (A : ℝ) (hA : 0 ≤ A) :
    H3RadialLocalEstimate Ω b p read A := by
  let _ : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (subset_closure : (Ω : Set D) ⊆ closure ↑Ω)).trans_lt
      hbd.isCompact_closure.measure_lt_top⟩
  have hfin : Module.finrank ℝ D = 2 := by simp
  have hq : (Module.finrank ℝ D : ℝ≥0) < 4 := by rw [hfin]; norm_num
  have hq₁ : (2 : ℝ≥0∞)⁻¹ ≤ (4 : ℝ≥0∞)⁻¹ + 1 * (Module.finrank ℝ D : ℝ≥0∞)⁻¹ := by
    rw [hfin, Nat.cast_ofNat, one_mul]
    exact self_le_add_left _ _
  have hq₂ : (4 : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr (by norm_num)
  obtain ⟨T, hT⟩ := Wkp.exists_morreyEmbeddingL_of_isLipschitzDomainWith_image
    (p := 2) (q := 4) e hΩ hbd 1 hq
    (by simpa only [ENNReal.coe_ofNat, Nat.cast_one] using hq₁)
    (by simpa only [ENNReal.coe_ofNat] using hq₂)
  obtain ⟨δ, B, K, hδ, hB, hK, hpatch⟩ := exists_H3_radial_patch_bounds T hT b A hA
  have hmul := exists_planar_H3_mul_of_model e hΩ hbd
  have hd := dense_planar_smooth_wkp_of_isometric_lipschitz e hΩ hbd 3
  obtain ⟨C, hC, hrem⟩ := exists_H3_radial_remainder_difference_of_dense_smooth
    hmul b p read B K δ hB hK hδ hd
  exact ⟨δ, C, hδ, hC, fun a ha hA₁ hA₂ => hrem a (hpatch a ha hA₁ hA₂)⟩

theorem h3_radial_local_estimate_ball (c : D) {r : ℝ} (hr : 0 < r)
    (b : OrthonormalBasis ι ℝ E) (p : ℝ) (read : E →L[ℝ] ℝ) (A : ℝ) (hA : 0 ≤ A) :
    let Ω : Opens D := ⟨ball c r, isOpen_ball⟩
    H3RadialLocalEstimate Ω b p read A := by
  intro Ω
  let e : D ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) :=
    Complex.orthonormalBasisOneI.repr.symm.trans Complex.equivRealProdL2
  have himg : (e '' (Ω : Set D)).IsLipschitzDomainWith 1 := by
    change (e '' ball c r).IsLipschitzDomainWith 1
    rw [e.image_ball]
    exact isLipschitzDomainWith_ball (e c) hr one_pos
  exact h3_radial_local_estimate_of_model e himg isBounded_ball b p read A hA

theorem h3_radial_local_estimate_halfBall (k : Fin 2) (r : ℝ)
    (b : OrthonormalBasis ι ℝ E) (p : ℝ) (read : E →L[ℝ] ℝ) (A : ℝ) (hA : 0 ≤ A) :
    let Ω : Opens D := coordinateHalfBall k r
    H3RadialLocalEstimate Ω b p read A := by
  intro Ω
  obtain ⟨e, L, himg⟩ := exists_model_flatHalfBall k r
  have hbd : Bornology.IsBounded (Ω : Set D) := by
    change Bornology.IsBounded (coordinateHalfBall k r : Set D)
    rw [coe_coordinateHalfBall]
    exact (isBounded_ball : Bornology.IsBounded (ball (0 : D) r)).subset inter_subset_left
  exact h3_radial_local_estimate_of_model e himg hbd b p read A hA

#print axioms h3_radial_local_estimate_ball
#print axioms h3_radial_local_estimate_halfBall
end PLaplaceGenus.Wolff
