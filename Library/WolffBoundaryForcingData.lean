import WolffBoundaryChartForcingPatch
import WolffCompactChartMap

noncomputable section

open Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A smooth flattened boundary window, compactly contained in its
coordinates, supplies the fixed reflected forcing operator and its compact
support in the original coordinates. -/
theorem exists_boundary_forcingPatch_of_flattening
    {U Ω : Opens E} (e : OpenPartialHomeomorph E E)
    (he : ContDiff ℝ ∞ (e : E → E)) (heInv : ContDiffOn ℝ ∞ e.symm e.target)
    (heDet : ∀ q ∈ e.source, (fderiv ℝ e q).det ≠ 0)
    (heInvDet : ∀ q ∈ e.target, (fderiv ℝ e.symm q).det ≠ 0)
    {KU : Set E} (hKU : IsCompact KU) (hUK : (U : Set E) ⊆ KU) (hKSrc : KU ⊆ e.source)
    (hFlat : ∀ q ∈ U, q ∈ Ω ↔ e q ∈ wolffChartHalfPlane)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχplace : tsupport χ ⊆ e '' (U : Set E)) :
    ∃ (C : ℝ) (K₀ : Set E) (L : AffineSobolevSpace Ω 2 →L[ℝ] AffineSobolevSpace U 2),
      0 ≤ C ∧ IsCompact K₀ ∧ K₀ ⊆ U ∧
      (∀ u, (Wkp.value 2 (L u) : E → ℝ) =ᵐ[(volume : Measure E).restrict (U ⊓ Ω)]
        fun q => χ (e q) * Wkp.value 2 u q) ∧
      (∀ u, ∀ᵐ q ∂(volume : Measure E).restrict U, q ∉ K₀ → Wkp.value 2 (L u) q = 0) ∧
      ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → ∀ u,
        semiclassicalWkpNormSq h 2 (L u) ≤ C * semiclassicalWkpNormSq h 2 u := by
  let W := e '' (U : Set E)
  have hUS := hUK.trans hKSrc
  have hW : IsOpen W := e.isOpen_image_of_subset_source U.isOpen hUS
  let V : Opens E := ⟨W ∩ (wolffChartHalfPlane : Set E), hW.inter wolffChartHalfPlane.isOpen⟩
  have hVW : (V : Set E) ⊆ W := inter_subset_left
  have hVH : V ≤ wolffChartHalfPlane := inter_subset_right
  have hKT : IsCompact (e '' KU) := hKU.image_of_continuousOn he.continuous.continuousOn
  have hVT : (V : Set E) ⊆ e '' KU := hVW.trans (image_mono hUK)
  have hKTt : e '' KU ⊆ e.target := by
    rintro _ ⟨q, hq, rfl⟩
    exact e.map_source (hKSrc hq)
  have hVΩ : MapsTo e.symm V Ω := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := hVW hz
    rw [e.left_inv (hUS hq)]
    exact (hFlat q hq).mpr (hVH hz)
  have hInj : InjOn e.symm V := e.symm.injOn.mono (hVT.trans hKTt)
  obtain ⟨Φ, ⟨GΦ⟩, hΦ⟩ := exists_H2ChartMap_of_locally_smooth hKT e.open_target
    hVT hKTt heInv hInj hVΩ (fun q hq => heInvDet q (hKTt hq))
  obtain ⟨GΨ⟩ := H2ChartMap.nonempty_of_compact (V := (⊤ : Opens E)) hKU hUK he
    (e.injOn.mono hUS) (fun _ _ => trivial) (fun q hq => heDet q (hKSrc hq))
  have hSmall : MapsTo e (U ⊓ Ω : Opens E) V := by
    intro q hq
    change q ∈ (U : Set E) ∩ (Ω : Set E) at hq
    exact ⟨mem_image_of_mem _ hq.1, (hFlat q hq.1).mp hq.2⟩
  have hΦinv : ∀ q ∈ (U ⊓ Ω : Opens E), Φ (e q) = q := by
    intro q hq
    rw [hΦ (hVT (hSmall hq)), e.left_inv (hUS (show q ∈ U from hq.1))]
  obtain ⟨ψ, hψ, _, hψone, hψc, hψplace⟩ :=
    hχc.exists_contDiff_cutoff_eventuallyEq_one hW hχplace
  obtain ⟨A, hA, hχA, hχG, hχH⟩ := exists_H2_smooth_cutoff_bounds hχ hχc
  obtain ⟨B, hB, hψB, hψG, hψH⟩ := exists_H2_smooth_cutoff_bounds hψ hψc
  have hKV : (wolffChartHalfPlane : Set E) ∩ tsupport χ ⊆ V :=
    fun _ hq => ⟨hχplace hq.2, hq.1⟩
  have hPatch := exists_boundaryChart_forcingPatch GΦ GΨ inf_le_left hSmall hΦinv
    hVH (isClosed_tsupport χ) hKV hχ hψ
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
    (fun q hq => mem_of_mem_nhds (hψone q hq))
    hA hB (fun q _ => hχA q) (fun q _ => hχG q) (fun i q _ => hχH i q) hψB hψG hψH
  refine Exists.elim hPatch fun C hC => ?_
  rcases hC with ⟨L, hC, hLval, hLsupp, hLnorm⟩
  let K₀ := e.symm '' tsupport ψ
  have hK₀ : IsCompact K₀ := hψc.image_of_continuousOn
    (e.continuousOn_symm.mono (hψplace.trans ((image_mono hUK).trans hKTt)))
  have hK₀U : K₀ ⊆ U := by
    intro q hq
    obtain ⟨z, hz, rfl⟩ := hq
    obtain ⟨x, hx, rfl⟩ := hψplace hz
    rwa [e.left_inv (hUS hx)]
  refine ⟨C, K₀, L, hC, hK₀, hK₀U, hLval, ?_, hLnorm⟩
  intro u
  filter_upwards [hLsupp u, ae_restrict_mem U.isOpen.measurableSet] with q hq hqU hqK
  apply hq
  intro hqS
  exact hqK ⟨e q, hqS, e.left_inv (hUS hqU)⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_boundary_forcingPatch_of_flattening
