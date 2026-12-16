import SingularCapSupportedBoundary
import SingularChainClip

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex TopologicalSpace Opens

namespace PLaplaceGenus

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

private abbrev Z₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
private abbrev C (X : TopCat.{0}) (L : ModuleCat.{0} ℤ) := (TopCat.toSSet.obj X).chainComplex L
private abbrev ch {X Y : TopCat.{0}} (f : X ⟶ Y) (L : ModuleCat.{0} ℤ) :=
  SSet.chainComplexMap (TopCat.toSSet.map f) L
private abbrev Y {X : TopCat.{0}} (U : Opens X) := (Opens.toTopCat X).obj U

private abbrev partialCap (X : TopCat.{0}) (L : ModuleCat.{0} ℤ)
    (p q n : ℕ) (h : p + q = n) :=
  TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal (ρ_ Z₀).inv)
    ((TopCat.toSSet.obj X).chainComplexPairing (ρ_ L).hom) p q n h

/-- A partial cap chain has the signed boundary represented by the cap
with its cochain coboundary in the smaller open. -/
theorem supported_singularCapChain_partial_boundary
    (X : TopCat.{0}) (L : ModuleCat.{0} ℤ) (U W : Opens X) (hWU : W ≤ U) (A : Set X)
    (p q n : ℕ) (h : p + q = n)
    (φ : (C X Z₀).X p ⟶ L) (β : (C X Z₀).X (p + 1) ⟶ L)
    (hβ : (C X Z₀).d (p + 1) p ≫ φ = β)
    (z : (C X Z₀).X (n + 1)) (w : (C (TopCat.of A) Z₀).X n)
    (hφ : (ch (TopCat.ofHom (ContinuousMap.subtypeVal A)) Z₀).f p ≫ φ = 0)
    (hz : (ch (TopCat.ofHom (ContinuousMap.subtypeVal A)) Z₀).f n w = (C X Z₀).d (n + 1) n z)
    (aU : (C (Y U) L).X (q + 1)) (aW : (C (Y W) L).X q)
    (hu : (ch (Opens.inclusion' U) L).f (q + 1) aU =
      partialCap X L p (q + 1) (n + 1) (by omega) φ z)
    (hw : (ch (Opens.inclusion' W) L).f q aW =
      partialCap X L (p + 1) q (n + 1) (by omega) β z) :
    (C (Y U) L).d (q + 1) q aU =
      ((-1 : ℤ) ^ (p + 1)) • (ch ((Opens.toTopCat X).map (homOfLE hWU)) L).f q aW := by
  let f := ch (Opens.inclusion' U) L
  let g := ch ((Opens.toTopCat X).map (homOfLE hWU)) L
  have : Mono (f.f q) := mono_of_mono_fac (singularChainClip_inclusion L U q)
  apply (ModuleCat.mono_iff_injective (f.f q)).mp inferInstance
  rw [← HomologicalComplex.Hom.comm_apply, show f.f (q + 1) aU = _ from hu]
  have hComp : g ≫ f = ch (Opens.inclusion' W) L := by
    unfold g f ch
    erw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hgf : g.f q ≫ f.f q = (ch (Opens.inclusion' W) L).f q :=
    congrArg (fun j => j.f q) hComp
  have hgf' : f.f q (g.f q aW) = (ch (Opens.inclusion' W) L).f q aW :=
    ConcreteCategory.congr_hom hgf aW
  have hs := map_zsmul (f.f q).hom ((-1 : ℤ) ^ (p + 1)) (g.f q aW)
  change _ = f.f q (((-1 : ℤ) ^ (p + 1)) • g.f q aW)
  erw [hs,hgf',hw]
  exact supported_singularCapChain_boundary X L A p q n h φ β hβ z w hφ hz

end PLaplaceGenus

#print axioms PLaplaceGenus.supported_singularCapChain_partial_boundary
