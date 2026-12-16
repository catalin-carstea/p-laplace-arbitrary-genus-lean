module

public import WolffH3VectorJet
public import WolffH3RadialDense
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace TauCeti
open scoped ENNReal NNReal ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]
local notation "D" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Opens D}
local notation "V" => Wkp volume Ω 2 3
local notation "ν" => Measure.restrict (volume : Measure D) Ω
local notation "val" => Wkp.value (mu := volume) (Omega := Ω) (p := 2) 3

private theorem norm_iteratedFDeriv_triple_le (a g k : D → E)
    (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k)
    (n : ℕ) (x : D) :
    ‖iteratedFDeriv ℝ n (fun x => (a x,g x,k x)) x‖ ≤
      ‖iteratedFDeriv ℝ n a x‖ + (‖iteratedFDeriv ℝ n g x‖ + ‖iteratedFDeriv ℝ n k x‖) := by
  rw [iteratedFDeriv_prodMk ha.contDiffAt (hg.prodMk hk).contDiffAt (by simp : (n : ℕ∞ω) ≤ (⊤ : ℕ∞))]
  rw [iteratedFDeriv_prodMk hg.contDiffAt hk.contDiffAt (by simp : (n : ℕ∞ω) ≤ (⊤ : ℕ∞))]
  simp only [ContinuousMultilinearMap.opNorm_prod]
  exact (max_le_add_of_nonneg (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left _ _))).trans
    (add_le_add_right
      (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)) _)

/-- A uniformly bounded smooth background, together with the scalar Morrey
embedding, provides the annulus and the joint composition bounds uniformly
on a small doubled ball of smooth perturbations. -/
theorem exists_H3_radial_patch_bounds {α : ℝ≥0}
    (T : Wkp volume Ω 2 2 →L[ℝ] HolderSpace α (closure (Ω : Set D)) ℝ)
    (hT : ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      T u ⟨x, subset_closure hx⟩ = Wkp.value 2 u x)
    (b : OrthonormalBasis ι ℝ E) (A : ℝ) (hA : 0 ≤ A) :
    ∃ δ B L : ℝ, 0 < δ ∧ 1 ≤ B ∧ 0 ≤ L ∧ ∀ a : D → E, ContDiff ℝ ∞ a →
      (∀ x ∈ Ω, (1 / 2 : ℝ) ≤ ‖a x‖ ∧ ‖a x‖ ≤ 2 ∧ ‖iteratedFDeriv ℝ 1 a x‖ ≤ A) →
      (∀ n ∈ ({2,3} : Set ℕ), MemLp (iteratedFDeriv ℝ n a) 2 ν ∧
        lpNorm (iteratedFDeriv ℝ n a) 2 ν ≤ A) →
      ∀ (u v : ι → V) (g k : D → E),
        ‖u‖ ≤ 2 * δ → ‖v‖ ≤ 2 * δ → ContDiff ℝ ∞ g → ContDiff ℝ ∞ k →
        (∀ i, (val (u i) : D → ℝ) =ᵐ[ν] fun x => b.repr (g x) i) →
        (∀ i, (val (v i) : D → ℝ) =ᵐ[ν] fun x => b.repr (k x) i) →
        H3RadialPatchBounds Ω (fun x => (a x,g x,k x)) B L := by
  obtain ⟨J, hJ, hjet⟩ := exists_H3_vector_jet_bound T hT b
  let δ := 1 / (8 * J)
  have hJ₀ : 0 < J := lt_of_lt_of_le zero_lt_one hJ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hJs : J * (2 * δ) = 1 / 4 := by
    dsimp [δ]
    field_simp [hJ₀.ne']
    ring
  refine ⟨δ, A + 1, lpNorm (1 : D → ℝ) 2 ν + 2 * (A + 1), hδ,
    by linarith, add_nonneg lpNorm_nonneg (by positivity), ?_⟩
  intro a ha hAnn hAjet u v g k hu hv hg hk huval hvval
  obtain ⟨hg₁, hgN⟩ := hjet u g hg huval
  obtain ⟨hk₁, hkN⟩ := hjet v k hk hvval
  have hUg : J * ‖u‖ ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hu hJ₀.le).trans_eq hJs
  have hVk : J * ‖v‖ ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hv hJ₀.le).trans_eq hJs
  let f (x : D) := (a x,g x,k x)
  have hf : ContDiff ℝ ∞ f := ha.prodMk (hg.prodMk hk)
  have hHigh (n : ℕ) (hn : n ∈ ({2,3} : Set ℕ)) :
      MemLp (iteratedFDeriv ℝ n f) 2 ν ∧ lpNorm (iteratedFDeriv ℝ n f) 2 ν ≤ A + 1 := by
    obtain ⟨hMa, hNa⟩ := hAjet n hn
    obtain ⟨hMg, hNg⟩ := hgN n hn
    obtain ⟨hMk, hNk⟩ := hkN n hn
    let fa (x : D) := ‖iteratedFDeriv ℝ n a x‖
    let fg (x : D) := ‖iteratedFDeriv ℝ n g x‖
    let fk (x : D) := ‖iteratedFDeriv ℝ n k x‖
    have hS : MemLp (fa + (fg + fk)) 2 ν := hMa.norm.add (hMg.norm.add hMk.norm)
    have hM : AEStronglyMeasurable (iteratedFDeriv ℝ n f) ν :=
      (hf.continuous_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ (⊤ : ℕ∞))).aestronglyMeasurable
    have hd : ∀ᵐ x ∂ν, ‖iteratedFDeriv ℝ n f x‖ ≤ (fa + (fg + fk)) x :=
      ae_of_all _ (norm_iteratedFDeriv_triple_le a g k ha hg hk n)
    refine ⟨hS.mono' hM hd, ?_⟩
    have h := ENNReal.toReal_mono hS.eLpNorm_ne_top (eLpNorm_mono_ae_real hM hd)
    change lpNorm (iteratedFDeriv ℝ n f) 2 ν ≤ lpNorm (fa + (fg + fk)) 2 ν at h
    refine h.trans ?_
    have hsum := (lpNorm_add_le hMa.norm (g := fg + fk) (by norm_num)).trans
      (add_le_add_right (lpNorm_add_le hMg.norm (g := fk) (by norm_num)) _)
    rw [show lpNorm fa 2 ν = _ from lpNorm_norm hMa.aestronglyMeasurable 2,
      show lpNorm fg 2 ν = _ from lpNorm_norm hMg.aestronglyMeasurable 2,
      show lpNorm fk 2 ν = _ from lpNorm_norm hMk.aestronglyMeasurable 2] at hsum
    exact hsum.trans (by linarith [hNg.trans hUg, hNk.trans hVk])
  have hf₂ := hHigh 2 (by simp)
  have hf₃ := hHigh 3 (by simp)
  refine ⟨(hf.of_le (by simp)).contDiffOn, ?_, ?_, hf₂.1, hf₃.1, ?_⟩
  · intro x hx
    exact ⟨(hAnn x hx).1, (hAnn x hx).2.1, (hg₁ x hx).1.trans hUg, (hk₁ x hx).1.trans hVk⟩
  · intro x hx
    exact (norm_iteratedFDeriv_triple_le a g k ha hg hk 1 x).trans (by
      linarith [(hAnn x hx).2.2, (hg₁ x hx).2.trans hUg, (hk₁ x hx).2.trans hVk])
  · linarith [hf₂.2, hf₃.2]

#print axioms exists_H3_radial_patch_bounds
end PLaplaceGenus.Wolff
