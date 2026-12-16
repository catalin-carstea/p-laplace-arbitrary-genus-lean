import SurfaceMorseDefiningFunction
import MorseBandEulerCharacteristic

noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- The original bordered surface has finite CW type. Its Euler
characteristic is the signed Morse count in the ambient regular band. -/
theorem Data.exists_morseEulerCharacteristic (d : Data M) :
    ∃ (hCW : FiniteCWType M) (g : C^∞⟮𝓡 2, d.Space; 𝓘(ℝ), ℝ⟯) (b : ℝ),
      b < 0 ∧ IsMorse (𝓡 2) g ∧ IsRegularValue (𝓡 2) 𝓘(ℝ) g 0 ∧
      g ⁻¹' Icc b 0 = range d.inclusion ∧
      EqOn g d.signedDefiningFunction {x | time x ≤ d.a/2} ∧
      @eulerChar M _ hCW = ∑ᶠ n : ℕ, (-1 : ℤ)^n * Nat.card
        {x ∈ criticalPoints (𝓡 2) g ∩ g ⁻¹' Ioc b 0 | manifoldMorseIndex (𝓡 2) g x = n} := by
  obtain ⟨g,b,hb,hg,hregb,hreg,hempty,hband,hgEq⟩ := d.exists_morseDefiningBand
  have hK : IsCompact (g ⁻¹' Icc b 0) := hband.symm ▸ d.compact_inclusion
  have hu : range d.inclusion = {x | g x ≤ 0} := by
    rw [← hband]
    ext x
    refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
    by_contra hx
    have he : x ∈ g ⁻¹' Iic b := (lt_of_not_ge hx).le
    simp [hempty] at he
  obtain ⟨hC,hEuler⟩ := exists_finiteCWType_eulerChar_of_empty_lower_morseBand hg hb.le
    hK hregb hreg hempty
  let _ := hC
  let e := d.inclusion_embedding.toHomeomorph.trans (Homeomorph.setCongr hu)
  let hCW := e.finiteCWType
  let _ := hCW
  exact ⟨hCW,g,b,hb,hg,hreg,hband,hgEq,e.eulerChar_eq.trans hEuler⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_morseEulerCharacteristic
