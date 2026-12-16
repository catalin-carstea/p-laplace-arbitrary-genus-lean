import CompactSupportDualityVanishing
import TauCeti.Order.SupClosed

noncomputable section

open CategoryTheory Limits Set TopologicalSpace Topology AlgebraicTopology Module TauCeti

namespace PLaplaceGenus

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
  (L : ModuleCat.{0} ℤ)

private abbrev VanX := TopCat.of M

private abbrev VanZ := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- The actual oriented cap duality is invertible in complementary
degrees, and compact-support cohomology vanishes above dimension. -/
def HasOpenCapDualityAndVanishing (U : Opens (VanX (M := M))) : Prop :=
  (∀ p q (h : p + q = n), IsIso (openCompactSupportDuality o hn L p q h U)) ∧
    (∀ p > n, IsZero ((TopCat.of U).compactSupportCohomology VanZ ℤ L p))

/-- Propagate duality and degree vanishing simultaneously from an
intersection-stable basis, through its finite unions and then through
the actual directed colimit of these unions. -/
theorem compactSupport_duality_and_vanishing_of_basis
    (B : Set (Opens (VanX (M := M)))) (hB : Opens.IsBasis B) (hInt : InfClosed B)
    (hEmpty : HasOpenCapDualityAndVanishing o hn L ⊥)
    (hLocal : ∀ U ∈ B, HasOpenCapDualityAndVanishing o hn L U)
    (hGlue : ∀ U V, HasOpenCapDualityAndVanishing o hn L U →
      HasOpenCapDualityAndVanishing o hn L V →
      HasOpenCapDualityAndVanishing o hn L (U ⊓ V) →
      HasOpenCapDualityAndVanishing o hn L (U ⊔ V)) :
    (∀ p q (h : p + q = n), IsIso (o.dualityMap hn L p q h)) ∧
      (∀ p > n, IsZero ((VanX (M := M)).compactSupportCohomology VanZ ℤ L p)) := by
  classical
  let J := {s : Finset (Opens (VanX (M := M))) // ∀ U ∈ s, U ∈ B}
  have : Nonempty J := ⟨⟨∅, by simp⟩⟩
  have : IsDirected J (· ≤ ·) := ⟨fun s t =>
    ⟨⟨s.val ∪ t.val, by
      intro U hU
      rcases Finset.mem_union.mp hU with hS | hT
      · exact s.property U hS
      · exact t.property U hT⟩, Finset.subset_union_left, Finset.subset_union_right⟩⟩
  let V : J → Opens (VanX (M := M)) := fun s => s.val.sup id
  have hV : Monotone V := fun _ _ hab => Finset.sup_mono hab
  have hCover : ⨆ s, V s = ⊤ := by
    apply top_unique
    intro x hx
    obtain ⟨W, hWB, hxW, -⟩ := Opens.isBasis_iff_nbhd.mp hB (U := ⊤) hx
    exact Opens.mem_iSup.mpr ⟨⟨{W}, by simpa using hWB⟩, by simpa [V] using hxW⟩
  have hv (s : J) : HasOpenCapDualityAndVanishing o hn L (V s) :=
    finset_sup_of_inf_closed (HasOpenCapDualityAndVanishing o hn L)
      hInt hEmpty hLocal hGlue s.val s.property
  exact ⟨fun p q h => isIso_compactSupportDuality_of_directedOpenCover o hn L p q h hV hCover
    (fun s => (hv s).1 p q h),
    fun p hp => isZero_compactSupportCohomology_of_directedOpenCover hV hCover L p
      (fun s => (hv s).2 p hp)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.compactSupport_duality_and_vanishing_of_basis
