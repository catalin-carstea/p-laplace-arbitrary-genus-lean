import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Basic

noncomputable section

open Set CategoryTheory Limits TopologicalSpace Topology AlgebraicTopology Module TauCeti

namespace PLaplaceGenus

private abbrev FCZ := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- Excision through an open embedding carries the orientation class
of the exact preimage of a compact support to the orientation class
of that support. This form keeps the target support fixed. -/
theorem localHomologyMap_fundamentalClassOn_preimage
    {M U E : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace U] [T2Space U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [ChartedSpace E U]
    {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
    {j : C(U,M)} (hj : IsOpenEmbedding j) {A : Set M} (hA : IsCompact A)
    {K : Set U} (hK : IsCompact K) (hAK : j ⁻¹' A = K) (hRange : A ⊆ range j) :
    localHomologyMap FCZ j hAK.subset n ((o.comap hj).fundamentalClassOn hn hK) =
      o.fundamentalClassOn hn hA := by
  symm
  apply (o.comap hj).eq_localHomologyMap_fundamentalClassOn hn hj hK hAK hA.isClosed hRange
  intro x hx
  rw [o.localHomologyRestriction_fundamentalClassOn hn hA hx]
  rw [← o.localOrientationEquiv_comap_apply hj x, IsOpenEmbedding.coe_localOrientationEquiv]

end PLaplaceGenus

#print axioms PLaplaceGenus.localHomologyMap_fundamentalClassOn_preimage
