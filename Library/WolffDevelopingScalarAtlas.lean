import WolffSurfaceScalarOverlapGluing

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Finite local inverse branches of one developing coordinate map. The
overlap sets refer to intersections of the surface patches, which may
differ from the intersections of their planar images. -/
structure DevelopingScalarAtlas {M ι : Type*} [MeasurableSpace M]
    (μ : Measure M) (Ω : ι → Opens E) where
  patch : ι → Set M
  measurable_patch : ∀ i, MeasurableSet (patch i)
  covers : (univ : Set M) ⊆ ⋃ i, patch i
  read : ι → E → M
  plane : M → E
  measurable_plane : Measurable plane
  chartMeasure : ∀ i, MeasurePreserving (read i) ((volume : Measure E).restrict (Ω i))
    (μ.restrict (patch i))
  inverse_ae : ∀ i, plane ∘ read i =ᵐ[(volume : Measure E).restrict (Ω i)] id
  overlap : ι → ι → Opens E
  overlap_le_left : ∀ i j, overlap i j ≤ Ω i
  overlap_le_right : ∀ i j, overlap i j ≤ Ω j
  read_eq_overlap : ∀ i j, read i =ᵐ[(volume : Measure E).restrict (overlap i j)] read j
  overlapMeasure : ∀ i j,
    MeasurePreserving (read i) ((volume : Measure E).restrict (overlap i j))
      (μ.restrict (patch i ∩ patch j))

variable {M ι : Type*} [MeasurableSpace M] [Fintype ι] {μ : Measure M}
variable {Ω : ι → Opens E}

/-- Local measurable scalar readings that agree on the physical sheets'
overlaps have one measurable surface representative. -/
theorem exists_surfaceScalar_of_developingAtlas_measurableReadings
    (A : DevelopingScalarAtlas μ Ω) (V : ι → E → ℝ) (hV : ∀ i, Measurable (V i))
    (hv : ∀ i j, V i =ᵐ[(volume : Measure E).restrict (A.overlap i j)] V j) :
    ∃ g : M → ℝ, Measurable g ∧ ∀ i,
      V i =ᵐ[(volume : Measure E).restrict (Ω i)] g ∘ A.read i := by
  let f (i : ι) : M → ℝ := V i ∘ A.plane
  have hf (i : ι) : Measurable (f i) := (hV i).comp A.measurable_plane
  have he (i j : ι) : f i =ᵐ[μ.restrict (A.patch i ∩ A.patch j)] f j := by
    rw [← (A.overlapMeasure i j).map_eq]
    apply (ae_map_iff (A.overlapMeasure i j).aemeasurable (measurableSet_eq_fun (hf i) (hf j))).2
    have hInv := ae_mono (Measure.restrict_mono_set (volume : Measure E) (A.overlap_le_left i j))
      (A.inverse_ae i)
    filter_upwards [hInv, hv i j] with x hx he
    change A.plane (A.read i x) = x at hx
    simpa only [f, Function.comp_apply, hx] using he
  obtain ⟨g, hg, hge⟩ := exists_measurable_surfaceScalar_of_ae_overlaps
    A.patch A.measurable_patch f hf he
  refine ⟨g, hg, ?_⟩
  intro i
  have hgMap : g =ᵐ[Measure.map (A.read i) ((volume : Measure E).restrict (Ω i))] f i := by
    rw [(A.chartMeasure i).map_eq]
    exact hge i
  filter_upwards [ae_of_ae_map (A.chartMeasure i).aemeasurable hgMap,
    A.inverse_ae i] with x hx hi
  change A.plane (A.read i x) = x at hi
  change g (A.read i x) = V i (A.plane (A.read i x)) at hx
  rw [hi] at hx
  exact hx.symm

theorem exists_surfaceScalar_of_developingAtlas_readings
    (A : DevelopingScalarAtlas μ Ω) {k : ℕ} (v : ChartSobolevProduct Ω k)
    (hv : ∀ i j, (Wkp.value k (v i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (A.overlap i j)]
      (Wkp.value k (v j) : E → ℝ)) :
    ∃ g : M → ℝ, Measurable g ∧ ∀ i,
      (Wkp.value k (v i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] g ∘ A.read i :=
  exists_surfaceScalar_of_developingAtlas_measurableReadings A (fun i => Wkp.value k (v i))
    (fun _ => (Lp.stronglyMeasurable _).measurable) hv

#print axioms exists_surfaceScalar_of_developingAtlas_readings
end PLaplaceGenus.Wolff
