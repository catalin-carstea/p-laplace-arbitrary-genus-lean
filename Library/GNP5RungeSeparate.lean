import GNP5RungeOver
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.RiemannRoch
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Meromorphic

/-!
# Holomorphic functions on the punctured double separate points

The last input of the lift in `GNP5RungeOver`. On a compact connected Riemann surface `X` and for
distinct points `x, y` different from `p`, some meromorphic function with poles only at `p`
vanishes at `x` and not at `y` (`exists_meromorphic_separating`). Proof: for
`D = k[p] - [x] - [y]` with `k = 2g + 1`, both `D` and `D + [y]` have degree `> 2g - 2`, so
`H¹(𝒪(D)) = H¹(𝒪(D + [y])) = 0` (Tau Ceti, Serre duality) and Riemann–Roch gives
`h⁰(D + [y]) = h⁰(D) + 1`. A section of `𝒪(D + [y])` outside `𝒪(D)` has order exactly `0` at `y`
(`MeromorphicFunction.exists_order_eq_neg_of_finrank_lt`).

On the punctured double the finite part of such a function is `doubleJ`-holomorphic, which gives
`GNChain.holSeparatesPoints_doubleJ` and, with `GNP5RungeOver`, the analytic input
`RungeOverPolyDense` for the proper map `F` with no premise left
(`GNChain.rungeOverPolyDense_doubleJ`, `GNChain.p5_of_doubleJ_loopsOverPoly`).
-/

noncomputable section
open Set Function Filter Topology TauCeti TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.GNIntegrate.RungeFiber

open TauCeti.RiemannSurface TauCeti.AlgebraicGeometry

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- **Meromorphic functions with one pole separate points.** For `x ≠ y`, both different from
`p`, some meromorphic function is finite off `p`, vanishes at `x` and is nonzero at `y`. -/
theorem exists_meromorphic_separating {p x y : X} (hxp : x ≠ p) (hyp : y ≠ p) (hxy : x ≠ y) :
    ∃ f : MeromorphicFunction X, (∀ z, z ≠ p → f z ≠ OnePoint.infty) ∧ f x = ((0 : ℂ) : OnePoint ℂ) ∧
      f y ≠ ((0 : ℂ) : OnePoint ℂ) := by
  classical
  set g : ℕ := analyticGenus X
  set k : ℕ := 2 * g + 1
  set D : WeilDivisor X :=
    (k : ℤ) • WeilDivisor.ofPoint p - WeilDivisor.ofPoint x - WeilDivisor.ofPoint y
  set E : WeilDivisor X := D + WeilDivisor.ofPoint y
  have hdD : WeilDivisor.degree D = (k : ℤ) - 2 := by
    simp only [D, map_sub, map_zsmul, WeilDivisor.degree_ofPoint, smul_eq_mul, mul_one]
    ring
  have hdE : WeilDivisor.degree E = (k : ℤ) - 1 := by
    simp only [E, map_add, hdD, WeilDivisor.degree_ofPoint]
    ring
  have h1D : Module.finrank ℂ (divisorCechCohomology D 1) = 0 := by
    have := subsingleton_divisorCechCohomology_one_of_degree_gt (D := D) (by
      rw [hdD]; simp only [k]; push_cast; linarith)
    exact Module.finrank_zero_of_subsingleton
  have h1E : Module.finrank ℂ (divisorCechCohomology E 1) = 0 := by
    have := subsingleton_divisorCechCohomology_one_of_degree_gt (D := E) (by
      rw [hdE]; simp only [k]; push_cast; linarith)
    exact Module.finrank_zero_of_subsingleton
  have rD := finrank_divisorSheaf_euler_characteristic D
  have rE := finrank_divisorSheaf_euler_characteristic E
  rw [h1D, hdD] at rD
  rw [h1E, hdE] at rE
  have hlt : Module.finrank ℂ (divisorSections D ⊤) <
      Module.finrank ℂ (divisorSections (D + WeilDivisor.ofPoint y) ⊤) := by
    rw [← (divisorSheafSectionsEquiv D ⊤).finrank_eq,
      ← (divisorSheafSectionsEquiv (D + WeilDivisor.ofPoint y) ⊤).finrank_eq]
    have : (Module.finrank ℂ ((divisorSheaf D).obj.obj (Opposite.op ⊤)) : ℤ) <
        Module.finrank ℂ ((divisorSheaf E).obj.obj (Opposite.op ⊤)) := by
      push_cast at rD rE
      linarith
    exact_mod_cast this
  obtain ⟨f, hfy, hf⟩ := MeromorphicFunction.exists_order_eq_neg_of_finrank_lt hlt
  have cpx : WeilDivisor.ofPoint p x = 0 := WeilDivisor.coeff_ofPoint_of_ne hxp
  have cpy : WeilDivisor.ofPoint p y = 0 := WeilDivisor.coeff_ofPoint_of_ne hyp
  have cxx : WeilDivisor.ofPoint x x = 1 := WeilDivisor.coeff_ofPoint_self x
  have cyy : WeilDivisor.ofPoint y y = 1 := WeilDivisor.coeff_ofPoint_self y
  have cxy : WeilDivisor.ofPoint x y = 0 := WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hxy)
  have cyx : WeilDivisor.ofPoint y x = 0 := WeilDivisor.coeff_ofPoint_of_ne hxy
  refine ⟨f, fun z hz => ?_, ?_, ?_⟩
  · have cpz : WeilDivisor.ofPoint p z = 0 := WeilDivisor.coeff_ofPoint_of_ne hz
    have h := hf z
    simp only [D, Finsupp.sub_apply, Finsupp.smul_apply, cpz, smul_zero,
      zero_sub, sub_add_cancel] at h
    refine MeromorphicFunction.order_nonneg_iff.mp (le_trans ?_ h)
    have : 0 ≤ WeilDivisor.ofPoint x z := WeilDivisor.ofPoint_nonneg x z
    exact_mod_cast (by omega : (0 : ℤ) ≤ -(-WeilDivisor.ofPoint x z))
  · have h := hf x
    simp only [D, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, cpx, cxx, cyx,
      smul_zero] at h
    refine MeromorphicFunction.order_pos_iff.mp (lt_of_lt_of_le ?_ h)
    norm_num
  · have h := hfy
    simp only [D, Finsupp.sub_apply, Finsupp.smul_apply, cpy, cxy, cyy, smul_zero] at h
    have h0 : MeromorphicFunction.order y f = 0 := by rw [h]; norm_num
    exact (MeromorphicFunction.order_eq_zero_iff.mp h0).1

end PLaplaceGenus.GNIntegrate.RungeFiber

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNChain

open ComplexAtlas SurfaceDouble SurfaceExtension GNNonvanishing GNHolForm
open TauCeti.RiemannSurface RungeFiber

section CompactDouble

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

/-- **Holomorphic functions on the punctured double separate points.** The finite part of a
meromorphic function on the double with poles only at the puncture which vanishes at `x` and
not at `y` (`exists_meromorphic_separating`). -/
theorem holSeparatesPoints_doubleJ (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) : HolSeparatesPoints d b J := by
  classical
  intro x y hxy
  set A : AlmostComplexStructure (Space d) := ⟨J, hJ⟩
  have : CompactSpace (CRSurface A) := inferInstanceAs (CompactSpace (Space d))
  have : T2Space (CRSurface A) := inferInstanceAs (T2Space (Space d))
  have : ConnectedSpace (CRSurface A) := inferInstanceAs (ConnectedSpace (Space d))
  set p₀ : Space d := backPoint d b
  have hinj : ∀ {u v : Space d}, toCRSurface A u = toCRSurface A v → u = v :=
    fun h => (toCRSurface A).injective h
  obtain ⟨f, hfin, hfx, hfy⟩ := exists_meromorphic_separating (X := CRSurface A)
    (p := toCRSurface A p₀) (x := toCRSurface A x.val) (y := toCRSurface A y.val)
    (fun h => x.2 (hinj h)) (fun h => y.2 (hinj h))
    (fun h => hxy (Subtype.ext (hinj h)))
  set F : CRSurface A → ℂ := f.finitePart
  set W : Set (Space d) := {p₀}ᶜ
  have hW : IsOpen W := isOpen_compl_singleton
  have hFW : ∀ y ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (toCRSurface A y) := fun y hy =>
    f.mdifferentiableAt_finitePart (hfin _ fun h => hy (hinj h))
  have hSW : ∀ q : Punctured d b, q.val ∈ W := fun q => q.2
  set G : Space d → ℂ := F ∘ toCRSurface A
  set Fs : Punctured d b → ℂ := fun y => G y.val
  have hGsm : ∀ y ∈ W, ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ G y := fun y hy =>
    (readout_at A hW hFW hy (mem_crChartAt_source A y)).1
  have hFs : ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ Fs := fun q =>
    contMDiffAt_comp_val (Punctured d b) (hGsm q.val (hSW q))
  have hdFs : ∀ (q : Punctured d b) (v : EM), cDeriv (I := I₂) Fs q v = crDeriv G q.val v :=
    fun q v => cDeriv_comp_val (Punctured d b) ((hGsm q.val (hSW q)).mdifferentiableAt
      (by simp)) v
  have hhol : IsHolomorphicFun (doubleJ b J) Fs := by
    refine ⟨hFs, fun q v => ?_⟩
    rw [hdFs, hdFs]
    exact cr_readout_at A hW hFW (hSW q) v
  have hcoe : ∀ q : Punctured d b, ((Fs q : ℂ) : OnePoint ℂ) = f (toCRSurface A q.val) :=
    fun q => MeromorphicFunction.coe_finitePart (hfin _ fun h => q.2 (hinj h))
  refine ⟨Fs, hhol, fun h => hfy ?_⟩
  rw [← hcoe y, ← h, hcoe x, hfx]

/-- **The analytic input over `F`, without premises.** For every `doubleJ`-holomorphic `F` with
finite fibres, `RungeOn` holds on `F⁻¹ L` for every planar `L` with polynomial density. -/
theorem rungeOverPolyDense_doubleJ (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) {F : Punctured d b → ℂ}
    (hF : IsHolomorphicFun (doubleJ b J) F) (hfin : ∀ w : ℂ, (F ⁻¹' {w}).Finite) :
    RungeOverPolyDense d b J F :=
  rungeOverPolyDense_of_separates d b J hF hfin ((holSeparatesPoints_doubleJ d b J hJ).fibers F)

/-- **P5 on the compact double from the loops premise over a planar set with polynomial
density.** The only remaining input is topological: for every holomorphic, open, proper
`F : S → ℂ` with finite fibres, loops generating `π₁(S)` with private regular points inside
`F⁻¹ L` for some compact `L ⊆ ℂ` with `PolyDense L`. -/
theorem p5_of_doubleJ_loopsOverPoly (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v)
    (hT : ∀ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F → IsOpenMap F →
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) → (∀ w : ℂ, (F ⁻¹' {w}).Finite) →
      P5LoopsOverPoly d b F) :
    P5 d b J :=
  p5_of_doubleJ_overPoly d b J hJ fun F hF hFo hFp hfin =>
    ⟨(holSeparatesPoints_doubleJ d b J hJ).fibers F, hT F hF hFo hFp hfin⟩

/-- **P5 on the compact double from the unchanged loops premise and planar Mergelyan.** -/
theorem p5_of_doubleJ_loopsOver_planarMergelyan (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (hM : PlanarMergelyan)
    (hT : ∀ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F → IsOpenMap F →
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) → P5LoopsOver d b F) :
    P5 d b J :=
  p5_of_doubleJ_over_planarMergelyan d b J hJ (holSeparatesPoints_doubleJ d b J hJ) hM hT

end CompactDouble

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.exists_meromorphic_separating
#print axioms PLaplaceGenus.GNIntegrate.GNChain.holSeparatesPoints_doubleJ
#print axioms PLaplaceGenus.GNIntegrate.GNChain.rungeOverPolyDense_doubleJ
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_doubleJ_loopsOverPoly
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_doubleJ_loopsOver_planarMergelyan
