import MorseCompactSublevel
import SurfaceExtensionTangent

noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- The signed extension of a compact bordered surface admits an ambient
Morse band with empty lower level and with the original surface as its
entire band. Its upper level has the exact signed-collar germ. -/
theorem Data.exists_morseDefiningBand (d : Data M) :
    ∃ (g : C^∞⟮𝓡 2, d.Space; 𝓘(ℝ), ℝ⟯) (b : ℝ),
      b < 0 ∧ IsMorse (𝓡 2) g ∧ IsRegularValue (𝓡 2) 𝓘(ℝ) g b ∧
      IsRegularValue (𝓡 2) 𝓘(ℝ) g 0 ∧
      g ⁻¹' Iic b = ∅ ∧ g ⁻¹' Icc b 0 = range d.inclusion ∧
      EqOn g d.signedDefiningFunction {x | time x ≤ d.a/2} := by
  let f : C^∞⟮𝓡 2, d.Space; 𝓘(ℝ), ℝ⟯ := ⟨d.signedDefiningFunction,d.smooth_signedDefiningFunction⟩
  have hK : IsCompact {x | f x ≤ 0} := d.inclusion_sublevel ▸ d.compact_inclusion
  have hd (x : d.Space) (hx : -d.a < f x) : mfderiv (𝓡 2) 𝓘(ℝ) f x ≠ 0 :=
    d.signedDefiningFunction_mfderiv_ne_zero (by
      change -d.a < -time x at hx
      linarith)
  obtain ⟨g,hg,hK',heq,hreg⟩ :=
    exists_morse_eqOn_band_of_compact_sublevel f d.width_pos hK hd
  have hcompact : IsCompact {x | g x ≤ 0} := hK'.symm ▸ hK
  obtain ⟨l,hl⟩ := hcompact.bddBelow_image g.contMDiff.continuous.continuousOn
  let b := min l 0 - 1
  have hb : b < 0 := by dsimp [b]; linarith [min_le_right l 0]
  have hbelow : ∀ x : d.Space, b < g x := by
    intro x
    by_cases hx : g x ≤ 0
    · have hlx := hl (mem_image_of_mem g hx)
      change l ≤ g x at hlx
      dsimp [b]
      linarith [min_le_left l 0]
    · exact hb.trans (lt_of_not_ge hx)
  refine ⟨g,b,hb,hg,fun x hx => (ne_of_gt (hbelow x) hx).elim,hreg,?_,?_,?_⟩
  · exact eq_empty_iff_forall_notMem.mpr fun x hx => (not_le_of_gt (hbelow x)) hx
  · rw [d.inclusion_sublevel]
    change g ⁻¹' Icc b 0 = {x | f x ≤ 0}
    rw [← hK']
    ext x
    exact ⟨fun h => h.2,fun h => ⟨(hbelow x).le,h⟩⟩
  · intro x hx
    apply heq
    change -d.a/2 ≤ -time x
    change time x ≤ d.a/2 at hx
    linarith

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_morseDefiningBand
