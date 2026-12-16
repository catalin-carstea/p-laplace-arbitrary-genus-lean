import WolffReferenceDevelopingWindows

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [Fintype ι] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- On one original sheet family, choose windows for the forcing
domain and windows covering the entire larger domain of the inverse. -/
theorem exists_twoDomainReferenceWindows
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hCover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS IE κ x)) (hInj : ∀ i, InjOn κ (c i).source)
    (f : M → ℝ) (hf : ContMDiff HS IR ∞ f) (a₁ a₂ : ℝ)
    {G : Set M} (hG : IsOpen G) (hGc : IsCompact (closure G))
    (hGi : closure G ⊆ (HS).interior M)
    (hD₁₂ : closure {x | f x < a₁} ⊆ {x | f x < a₂})
    (hD₂G : closure {x | f x < a₂} ⊆ G)
    (hC₂ : IsCompact (closure {x | f x < a₂}))
    (hReg₁ : ∀ x, f x = a₁ → mfderiv HS IR f x ≠ 0)
    (hReg₂ : ∀ x, f x = a₂ → mfderiv HS IR f x ≠ 0) :
    let D₁ := {x | f x < a₁}
    let D₂ := {x | f x < a₂}
    ∃ e : ι → OpenPartialHomeomorph M E,
      (∀ i, (e i).source = (c i).source ∩ G ∧ EqOn (e i) κ (e i).source) ∧
      Nonempty (ReferenceDevelopingWindows c e D₁ D₂ × ReferenceDevelopingWindows c e D₂ G) := by
  dsimp only
  have hGi' : G ⊆ (HS).interior M := subset_closure.trans hGi
  obtain ⟨e,he⟩ := exists_largerDomain_developingSheets c hc horient κ hκ hImm hInj ρ hρ hG hGi'
  have hD₂ : IsOpen {x | f x < a₂} := isOpen_lt hf.continuous continuous_const
  have hSub : {x | f x < a₂} ⊆ G := subset_closure.trans hD₂G
  have hInt₂ : closure {x | f x < a₂} ⊆ (HS).interior M := hD₂G.trans hGi'
  obtain ⟨Q₁⟩ := exists_referenceDevelopingWindows c hc hCover e (fun i => (he i).1)
    hSub hD₂ hC₂ hInt₂ f hf a₁ hD₁₂ hReg₁
  obtain ⟨Q₂⟩ := exists_referenceDevelopingWindows c hc hCover e (fun i => (he i).1)
    Subset.rfl hG hGc hGi f hf a₂ hD₂G hReg₂
  refine ⟨e,fun i => ⟨(he i).1,?_⟩,⟨Q₁,Q₂⟩⟩
  rw [(he i).2.1]
  exact fun _ _ => rfl

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_twoDomainReferenceWindows
