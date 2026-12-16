import GNP5RungeSeparate
import GNP5RungeHartogs
import GNP5Star
import GNP3Proved

/-!
# The analytic input of P5 for planar stars and null planar sets: no premise left

Combining the lift (`GNP5RungeOver`), separation of points on the punctured double
(`GNP5RungeSeparate`) and Hartogs–Rosenthal (`GNP5RungeHartogs`):

* `RungeFiber.volume_segment_eq_zero`, `RungeFiber.volume_planarStar_eq_zero`: segments and planar
  stars `⋃ c ∈ s, [c₀, c]` have Lebesgue measure zero.
* `RungeFiber.polyDense_of_noHoles_volume_eq_zero`, `RungeFiber.polyDense_planarStar`:
  polynomials are dense on compact null sets without holes, in particular on planar stars.
* `GNChain.P5LoopsOverNull`, `GNChain.P5LoopsOverStar`: the loops premise over a compact null
  planar set without holes, or over a planar star.
* `GNChain.rungeOn_preimage_doubleJ`: `RungeOn (F⁻¹ L)` for every holomorphic `F` with finite
  fibres and every compact null `L` without holes, unconditionally.
* `GNChain.p5_of_doubleJ_loopsOverNull`, `GNChain.p5_of_doubleJ_loopsOverStar` and
  `GNChain.immersion_of_loopsOverStar`: P5, and the immersion, from the loops premise alone.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory TauCeti
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.RungeFiber

/-- Segments in `ℂ` have Lebesgue measure zero: they lie on a real line. -/
theorem volume_segment_eq_zero (a b : ℂ) : volume (segment ℝ a b) = 0 := by
  have hsub : segment ℝ a b ⊆ (affineSpan ℝ ({a, b} : Set ℂ) : Set ℂ) :=
    (affineSpan ℝ ({a, b} : Set ℂ)).convex.segment_subset
      (mem_affineSpan ℝ (by simp)) (mem_affineSpan ℝ (by simp))
  refine measure_mono_null hsub (Measure.addHaar_affineSubspace volume _ fun H => ?_)
  have h := congrArg AffineSubspace.direction H
  rw [direction_affineSpan, AffineSubspace.direction_top, vectorSpan_pair] at h
  have hle := finrank_span_le_card (R := ℝ) ({a -ᵥ b} : Set ℂ)
  rw [h, finrank_top, Complex.finrank_real_complex] at hle
  simp at hle

/-- Planar stars have Lebesgue measure zero. -/
theorem volume_planarStar_eq_zero (s : Finset ℂ) (c₀ : ℂ) :
    volume (⋃ c ∈ s, segment ℝ c₀ c) = 0 :=
  (measure_biUnion_null_iff s.countable_toSet).2 fun c _ => volume_segment_eq_zero c₀ c

theorem isFilledIn_univ_of_noHoles {L : Set ℂ} (h : NoHoles L) : IsFilledIn L univ := by
  intro x hx hc
  have e : univ \ L = Lᶜ := by ext; simp
  rw [e] at hx hc
  exact h x hx hc.1

/-- **Polynomial density on compact null planar sets without holes.** -/
theorem polyDense_of_noHoles_volume_eq_zero {L : Set ℂ} (hL : IsCompact L) (h0 : volume L = 0)
    (hh : NoHoles L) : PolyDense L :=
  polyDense_of_volume_eq_zero hL h0 (isFilledIn_univ_of_noHoles hh)

/-- **Polynomial density on planar stars** (Mergelyan for stars). -/
theorem polyDense_planarStar (s : Finset ℂ) (c₀ : ℂ) : PolyDense (⋃ c ∈ s, segment ℝ c₀ c) :=
  let h := planarStar_hypotheses s c₀
  polyDense_of_noHoles_volume_eq_zero h.1 (volume_planarStar_eq_zero s c₀) h.2.2

end PLaplaceGenus.GNIntegrate.RungeFiber

namespace PLaplaceGenus.GNIntegrate.GNChain

open ComplexAtlas SurfaceDouble SurfaceExtension GNNonvanishing GNHolForm
open TauCeti.RiemannSurface RungeFiber

section Over

universe v

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [ConnectedSpace M] [Nonempty (Boundary M)]

/-- **Topological input over a null planar set.** A compact `L ⊆ ℂ` of measure zero without
holes, and loops in `F⁻¹ L` as in `P5LoopsOver`. -/
def P5LoopsOverNull (d : Data M) (b : Boundary M) (F : Punctured d b → ℂ) : Prop :=
  ∃ L : Set ℂ, IsCompact L ∧ volume L = 0 ∧ NoHoles L ∧ P5LoopsIn d b (F ⁻¹' L)

/-- **Topological input over a planar star.** Loops in `F⁻¹ (⋃ c ∈ s, [c₀, c])` as in
`P5LoopsOver`, for some finite `s ⊆ ℂ` and centre `c₀`. -/
def P5LoopsOverStar (d : Data M) (b : Boundary M) (F : Punctured d b → ℂ) : Prop :=
  ∃ (s : Finset ℂ) (c₀ : ℂ), P5LoopsIn d b (F ⁻¹' ⋃ c ∈ s, segment ℝ c₀ c)

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
theorem p5LoopsOverNull_of_star (d : Data M) (b : Boundary M) {F : Punctured d b → ℂ}
    (h : P5LoopsOverStar d b F) : P5LoopsOverNull d b F := by
  obtain ⟨s, c₀, hl⟩ := h
  have hp := planarStar_hypotheses s c₀
  exact ⟨_, hp.1, volume_planarStar_eq_zero s c₀, hp.2.2, hl⟩

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- A star premise also gives the original `P5LoopsOver`. -/
theorem p5LoopsOver_of_star (d : Data M) (b : Boundary M) {F : Punctured d b → ℂ}
    (h : P5LoopsOverStar d b F) : P5LoopsOver d b F := by
  obtain ⟨s, c₀, hl⟩ := h
  have hp := planarStar_hypotheses s c₀
  exact ⟨_, hp.1, hp.2.1, hp.2.2, hl⟩

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
theorem p5LoopsOverPoly_of_null (d : Data M) (b : Boundary M) {F : Punctured d b → ℂ}
    (h : P5LoopsOverNull d b F) : P5LoopsOverPoly d b F := by
  obtain ⟨L, hLc, h0, hh, hl⟩ := h
  exact ⟨L, hLc, polyDense_of_noHoles_volume_eq_zero hLc h0 hh, hl⟩

end Over

section CompactDouble

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

/-- **Runge–Mergelyan over null planar sets, unconditionally.** For a `doubleJ`-holomorphic
`F : S → ℂ` with finite fibres and a compact null `L ⊆ ℂ` without holes, holomorphic
restrictions are dense in `C(F⁻¹ L)` whenever `F⁻¹ L` is compact. -/
theorem rungeOn_preimage_doubleJ (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) {F : Punctured d b → ℂ}
    (hF : IsHolomorphicFun (doubleJ b J) F) (hfin : ∀ w : ℂ, (F ⁻¹' {w}).Finite)
    {L : Set ℂ} (hL : IsCompact L) (h0 : volume L = 0) (hh : NoHoles L)
    [CompactSpace (F ⁻¹' L)] : RungeOn (doubleJ b J) (F ⁻¹' L) :=
  rungeOverPolyDense_doubleJ d b J hJ hF hfin L (polyDense_of_noHoles_volume_eq_zero hL h0 hh)
    inferInstance

/-- **P5 from loops over null planar sets.** -/
theorem p5_of_doubleJ_loopsOverNull (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v)
    (hT : ∀ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F → IsOpenMap F →
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) → (∀ w : ℂ, (F ⁻¹' {w}).Finite) →
      P5LoopsOverNull d b F) :
    P5 d b J :=
  p5_of_doubleJ_loopsOverPoly d b J hJ fun F hF hFo hFp hfin =>
    p5LoopsOverPoly_of_null d b (hT F hF hFo hFp hfin)

/-- **P5 from loops over planar stars.** The only remaining input of P5 is topological: for
every `doubleJ`-holomorphic, open, proper `F : S → ℂ` with finite fibres, loops generating
`π₁(S)` with private regular points inside `F⁻¹ (⋃ c ∈ s, [c₀, c])`. -/
theorem p5_of_doubleJ_loopsOverStar (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v)
    (hT : ∀ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F → IsOpenMap F →
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) → (∀ w : ℂ, (F ⁻¹' {w}).Finite) →
      P5LoopsOverStar d b F) :
    P5 d b J :=
  p5_of_doubleJ_loopsOverNull d b J hJ fun F hF hFo hFp hfin =>
    p5LoopsOverNull_of_star d b (hT F hF hFo hFp hfin)

/-- **The immersion from loops over planar stars.** P3 is proved (`GNP3.p3`). -/
theorem immersion_of_loopsOverStar (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v)
    (hT : ∀ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F → IsOpenMap F →
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) → (∀ w : ℂ, (F ⁻¹' {w}).Finite) →
      P5LoopsOverStar d b F) :
    ∃ κ : Punctured d b → EM, ContMDiff I₂ I₂ ∞ κ ∧
      (∀ q, Function.Injective (mfderiv I₂ I₂ κ q)) ∧
      ∀ q v, planeD κ q (J q.val v) 0 = -(planeD κ q v 1) ∧
        planeD κ q (J q.val v) 1 = planeD κ q v 0 :=
  GNP3.immersion_of_P5 d b J hJ (p5_of_doubleJ_loopsOverStar d b J hJ hT)

end CompactDouble

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.volume_segment_eq_zero
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.volume_planarStar_eq_zero
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.isFilledIn_univ_of_noHoles
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.polyDense_of_noHoles_volume_eq_zero
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.polyDense_planarStar
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopsOverNull_of_star
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopsOver_of_star
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopsOverPoly_of_null
#print axioms PLaplaceGenus.GNIntegrate.GNChain.rungeOn_preimage_doubleJ
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_doubleJ_loopsOverNull
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_doubleJ_loopsOverStar
#print axioms PLaplaceGenus.GNIntegrate.GNChain.immersion_of_loopsOverStar
