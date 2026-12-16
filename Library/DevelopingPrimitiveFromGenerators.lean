import TauCeti.Geometry.Manifold.DeRham.Period
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Subpath

noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

variable {E H M F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Vanishing on generators of the actual fundamental group is enough
to integrate a smooth closed form to one global smooth primitive. -/
theorem exists_developingPrimitive_of_generatorPeriods
    (φ : RoughForm I M F 1) (hφ : IsSmoothForm I ∞ φ) (hclosed : mextDeriv φ = 0)
    (o : M) (γ : ι → Path o o)
    (hGen : Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦γ i⟧)) = ⊤)
    (hPeriod : ∀ i, pathClassIntegral φ ⟦γ i⟧ = 0) :
    ∃ u : M → F, ContMDiff I 𝓘(ℝ, F) ∞ u ∧
      ∀ x v, mfderiv I 𝓘(ℝ, F) u x v = φ x ![v] := by
  classical
  let P : FundamentalGroup M o →* Multiplicative F := (periodHom φ o).toMultiplicativeRight
  have hKer : Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦γ i⟧)) ≤ P.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact hPeriod i
  have hAll (q : Path.Homotopic.Quotient o o) : pathClassIntegral φ q = 0 := by
    have h : FundamentalGroup.fromPath q ∈ P.ker := hKer (hGen.symm ▸ Subgroup.mem_top _)
    exact h
  have hInd {x : M} (q r : Path.Homotopic.Quotient o x) :
      pathClassIntegral φ q = pathClassIntegral φ r := by
    have hz := hAll (q.trans r.symm)
    rw [pathClassIntegral_trans, pathClassIntegral_symm, ← sub_eq_add_neg] at hz
    exact sub_eq_zero.mp hz
  let u (x : M) := pathClassIntegral φ ⟦PathConnectedSpace.somePath o x⟧
  have hLocal (x : M) : ∃ g : M → F, ContMDiff I 𝓘(ℝ, F) ∞ g ∧
      ∃ U, x ∈ U ∧ IsPrimitiveOn φ g U ∧ u =ᶠ[𝓝 x] (fun y => u x - g x + g y) := by
    obtain ⟨g,hg,U,hx,hgU⟩ := exists_contMDiff_isPrimitiveOn (by simp : 1 ≤ (⊤ : ℕ∞)) hφ hclosed x
    refine ⟨g,hg,U,hx,hgU,?_⟩
    filter_upwards [(hgU.isOpen.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hx)] with y hy
    obtain ⟨q,hq⟩ := hy
    have hint := pathClassIntegral_mk_eq_sub_of_isPrimitiveOn
      (hφ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) hclosed hgU q hq
    calc
      u y = pathClassIntegral φ ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath o x)).trans
        (Path.Homotopic.Quotient.mk q)) := hInd _ _
      _ = u x + (g y - g x) := by rw [pathClassIntegral_trans,hint]; rfl
      _ = u x - g x + g y := by abel
  refine ⟨u,fun x => ?_,?_⟩
  · obtain ⟨g,hg,_,_,_,he⟩ := hLocal x
    exact (contMDiffAt_const.add hg.contMDiffAt).congr_of_eventuallyEq he
  · intro x v
    obtain ⟨g,hg,U,hx,hgU,he⟩ := hLocal x
    have he' : u =ᶠ[𝓝 x] (fun y => g y + (u x - g x)) := he.mono fun y hy =>
      hy.trans (add_comm ..)
    have hPrimitive := hgU.add_const (u x - g x)
    rw [he'.mfderiv_eq, ← hPrimitive.mextDeriv_eq x hx, mextDeriv_ofFunction_apply]
    rfl

omit [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- The period on a concatenated loop is the sum of its actual smooth
line integrals on the constituent paths. -/
theorem pathClassIntegral_concat_smoothPieces
    (φ : RoughForm I M F 1) (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0)
    (n : ℕ) (p : Fin (n + 1) → M) (Q : (k : Fin n) → Path (p k.castSucc) (p k.succ))
    (hQ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) I 1 (Q k).extend) :
    pathClassIntegral φ ⟦Path.concat p Q⟧ = ∑ k, pathIntegral φ (Q k).extend 0 1 := by
  induction n with
  | zero => simp [Path.Homotopic.Quotient.mk_refl, pathClassIntegral_refl]
  | succ n ih =>
    have e : (⟦Path.concat p Q⟧ : Path.Homotopic.Quotient (p 0) (p (Fin.last (n + 1)))) =
        (Path.Homotopic.Quotient.mk (Path.concat (p ∘ Fin.castSucc) fun k => Q k.castSucc)).trans
          (Path.Homotopic.Quotient.mk (Q (Fin.last n))) := by
      rw [Path.concat_succ]
      rfl
    rw [e]
    erw [pathClassIntegral_trans]
    erw [ih (p ∘ Fin.castSucc) (fun k => Q k.castSucc) (fun k => hQ k.castSucc)]
    rw [Fin.sum_univ_castSucc]
    rw [pathClassIntegral_mk_eq_pathIntegral hφ hclosed (hQ (Fin.last n))]
    exact fun t => ((Q (Fin.last n)).extend_apply t.property).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_developingPrimitive_of_generatorPeriods

#print axioms PLaplaceGenus.pathClassIntegral_concat_smoothPieces
