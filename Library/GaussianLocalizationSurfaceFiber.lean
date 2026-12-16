import GaussianLocalizationSurfaceDisk

/-!
# Lemma 13 on the surface: `SurfaceCGOAt` at a point with regular fiber

The per-point obligation of `SurfaceCGOPhaseRegular` (`PhaseGoodPointsCaller.lean`) is
`SurfaceCGOAt … p` for `p ∈ M°` with `f p ∉ f(∂M)` and regular interior fiber. Here the fiber
bookkeeping is discharged: the zero set of the phase `F` (= the fiber `f⁻¹(f p)`) is finite
because each of its points carries a local disk on which `F = w^D` (so it is isolated) and `M`
is compact; it is enumerated, and the disks are shrunk to be disjoint
(`SurfaceFiberDisks.ofPoints`).

* `finite_zeros_of_pointDisks` : the zero set of `F` is finite if each zero has local disk data.
* `nonempty_surfaceCGOAt_of_fiber` : **`SurfaceCGOAt` at `p`** from the CGO pair output, the
  `eq:small` limits, the separation `f p ∉ f(∂M)`, local disk data at each point of the fiber
  `f⁻¹(f p)` (positive density at `p`), and the amplitude choices of Lemma 4.
-/

open Set Matrix TopologicalSpace TauCeti Filter Metric MeasureTheory Bornology Function
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-- **Finiteness of the fiber.** The zeros of a continuous `F` on a compact space are finitely
many if each carries local disk data (`F ∘ φ = w^D`, `D ≠ 0`, `φ` open on the disk). -/
theorem finite_zeros_of_pointDisks [CompactSpace M] [MeasurableSpace M] {μ : Measure M}
    {F : M → ℂ} {D : ℕ} (hD : D ≠ 0) (hF : Continuous F)
    (d : ∀ x, F x = 0 → SurfaceFiberPointDisk μ F D x) : {x | F x = 0}.Finite := by
  have hS : IsClosed {x | F x = 0} := isClosed_eq hF continuous_const
  refine hS.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx => ?_)
  set e := d x hx
  refine ⟨e.φ '' ball 0 e.r, e.isOpen_image _ subset_rfl isOpen_ball, ?_⟩
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    rw [e.F_comp w hw, pow_eq_zero_iff hD] at hz
    rw [hz, e.φ_zero]
  · rintro rfl
    exact ⟨⟨0, mem_ball_self e.r_pos, e.φ_zero⟩, hx⟩

include hc horient in
/-- **`SurfaceCGOAt` at a point with regular fiber.** `F` is the CGO phase, vanishing exactly on
the fiber `f⁻¹(f p)` (e.g. `F = (f - f p)^D`); `f p ∉ f(∂M)`; each fiber point carries local
disk data (from regularity of the fiber in the isothermal charts), with positive density at
`p`; `|a p| = 1` and `a = 0` at the other fiber points. -/
theorem nonempty_surfaceCGOAt_of_fiber [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (g : SurfaceMetricInCharts c) (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂) (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) {C₁ C₂ : SurfaceConductivityDensity c}
    {f : M → ℂ} {p : M} (hbd : f p ∉ f '' (𝓡∂ 2).boundary M)
    {F a : M → ℂ} (hF : Continuous F) (ha : Continuous a) (hFf : ∀ z, F z = 0 ↔ f z = f p)
    {D : ℕ} (hD : 2 ≤ D)
    -- the CGO pair output
    {R : ℝ} {v₁ w₁ v₂ w₂ : ℂ → M → ℝ} {r₁ r₂ : ℂ → M → ℂ}
    (sv₁ : ∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (v₁ k))
    (sw₁ : ∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₁ k))
    (sv₂ : ∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (v₂ k))
    (sw₂ : ∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₂ k))
    (dv₁ : ∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
      chartDivergence (fun x => C₁.coeff i x *ᵥ surfaceChartCovector (v₁ k) (c i) x) q = 0)
    (dw₁ : ∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
      chartDivergence (fun x => C₁.coeff i x *ᵥ surfaceChartCovector (w₁ k) (c i) x) q = 0)
    (dv₂ : ∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
      chartDivergence (fun x => C₂.coeff i x *ᵥ surfaceChartCovector (v₂ k) (c i) x) q = 0)
    (dw₂ : ∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
      chartDivergence (fun x => C₂.coeff i x *ᵥ surfaceChartCovector (w₂ k) (c i) x) q = 0)
    (hprod : ∀ k z,
      (((s₁ z * v₁ k z : ℝ) : ℂ) + Complex.I * ((s₁ z * w₁ k z : ℝ) : ℂ)) *
        (((s₂ z * v₂ k z : ℝ) : ℂ) + Complex.I * ((s₂ z * w₂ k z : ℝ) : ℂ)) =
        gaussPhase F k z * ((a z + r₁ k z) * (starRingEnd ℂ) (a z + r₂ k z)))
    (hrsm : ∀ᶠ k in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (r₁ k) ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (r₂ k))
    (hsup : ∀ ε > 0, ∀ᶠ k in cobounded ℂ, ∀ z, ‖r₁ k z‖ ≤ ε ∧ ‖r₂ k z‖ ≤ ε)
    -- `eq:small` (Lemma 12), interior and boundary
    (hμ₁ : Tendsto (fun k : ℂ => ‖k‖ ^ ((2 : ℝ) / D) * ∫ z, ‖r₁ k z‖ ∂(bulkMeasure g ρ))
      (cobounded ℂ) (𝓝 0))
    (hμ₂ : Tendsto (fun k : ℂ => ‖k‖ ^ ((2 : ℝ) / D) * ∫ z, ‖r₂ k z‖ ∂(bulkMeasure g ρ))
      (cobounded ℂ) (𝓝 0))
    (hν₁ : Tendsto (fun k : ℂ => ‖k‖ ^ ((2 : ℝ) / D) * ∫ z, ‖r₁ k z‖ ∂(faceMeasure N s₁ s₂ ρ))
      (cobounded ℂ) (𝓝 0))
    (hν₂ : Tendsto (fun k : ℂ => ‖k‖ ^ ((2 : ℝ) / D) * ∫ z, ‖r₂ k z‖ ∂(faceMeasure N s₁ s₂ ρ))
      (cobounded ℂ) (𝓝 0))
    -- local disk data along the fiber, and the Lemma 4 amplitude choices
    (d : ∀ x, f x = f p → SurfaceFiberPointDisk (bulkMeasure g ρ) F D x)
    (hJ : ∀ x (hx : f x = f p), x = p → 0 < (d x hx).J 0)
    (ha_p : ‖a p‖ = 1) (ha_fib : ∀ x, f x = f p → x ≠ p → a x = 0) :
    Nonempty (SurfaceCGOAt C₁ C₂ s₁ s₂ (bulkMeasure g ρ) (faceMeasure N s₁ s₂ ρ)
      (potentialWeight g N s₁ s₂) (faceWeight N s₁ s₂ ρ) p) := by
  have hD0 : D ≠ 0 := by omega
  have hfin := finite_zeros_of_pointDisks hD0 hF fun x hx => d x ((hFf x).1 hx)
  obtain ⟨n, e, he⟩ := hfin.fin_embedding
  have hmem : ∀ i, f (e i) = f p := fun i => by
    have : e i ∈ range e := mem_range_self i
    rw [he] at this
    exact (hFf _).1 this
  have hp : p ∈ range e := by rw [he]; exact (hFf p).2 rfl
  obtain ⟨i₀, hi₀⟩ := hp
  have hzero : ∀ z, F z = 0 → ∃ i, z = e i := fun z hz => by
    have : z ∈ range e := by rw [he]; exact hz
    obtain ⟨i, rfl⟩ := this
    exact ⟨i, rfl⟩
  let Fd := SurfaceFiberDisks.ofPoints (fun i => e i) e.injective hzero (fun i => d (e i) (hmem i))
    i₀ hi₀ (hJ _ _ hi₀)
  refine nonempty_surfaceCGOAt hc horient hcover g N hN hs₁ hs₂ hs₁pos hs₂pos ρ hF ha
    (fun z hz hFz => hbd ⟨z, hz, (hFf z).1 hFz⟩) hD sv₁ sw₁ sv₂ sw₂ dv₁ dw₁ dv₂ dw₂ hprod hrsm
    hsup hμ₁ hμ₂ hν₁ hν₂ Fd ha_p fun i hi => ?_
  have h1 : Fd.φ i 0 = e i := (d (e i) (hmem i)).φ_zero
  change i ≠ i₀ at hi
  rw [h1]
  exact ha_fib _ (hmem i) fun h => hi (e.injective (h.trans hi₀.symm))

end PLaplaceGenus

#print axioms PLaplaceGenus.finite_zeros_of_pointDisks
#print axioms PLaplaceGenus.nonempty_surfaceCGOAt_of_fiber
