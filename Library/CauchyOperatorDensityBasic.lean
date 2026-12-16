import CauchyParametrixPush
import AnnihilatorWeylGlue
import Mathlib.Topology.UrysohnsLemma

/-!
# Global density of `∂̄`: the function spaces and the chart pieces

For a finite holomorphic chart family `F` on a Riemann surface `Y` and a set `X ⊆ Y`:

* `HolChartFamily.DensitySliceSpace F X` : the normed space `Π i, (coreSlice X i →ᵇ ℂ)` of bounded
  continuous coefficient families on the core slices over `X`, with the sup norm.
* `HolChartFamily.toSlice` : restriction of a family with coefficients continuous on the cores.
* `HolChartFamily.smoothCompact Y` : the space of smooth compactly supported functions on `Y`.
* `HolChartFamily.dbarSlice` : `v ↦ (∂̄ v)|_X`, a `ℂ`-linear map `smoothCompact Y → DensitySliceSpace F X`.
* `HolChartFamily.chartExt` : extension by zero of a coordinate function of chart `i`, smooth with
  compact support (`contMDiff_chartExt`, `hasCompactSupport_chartExt`), whose chart coefficients
  are the pushforward (`ofFun_chartExt`).
* `HolChartFamily.Cutoffs` : continuous cutoffs `χ i` with compact support in the chart targets,
  equal to `1` on open neighbourhoods `U i` of the cores, and the associated continuous maps
  `Cutoffs.pushL : (ℂ →ᵇ ℂ) →L[ℂ] DensitySliceSpace F X`, `f ↦ (push_i (χ_i f))|_X`.
-/

open Set Filter Function TauCeti Complex MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate BoundedContinuousFunction

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-! ### The space of continuous families on the core slices -/

/-- Bounded continuous coefficient families on the core slices over `X`. -/
abbrev DensitySliceSpace (X : Set Y) := (i : ι) → (F.coreSlice X i →ᵇ ℂ)

theorem exists_bound_core {a : ι → ℂ → ℂ} (ha : ∀ i, ContinuousOn (a i) (F.core i)) (i : ι) :
    ∃ C, ∀ z ∈ F.core i, ‖a i z‖ ≤ C :=
  (F.isCompact_core i).exists_bound_of_continuousOn (ha i)

/-- The restriction to the core slices of a family with coefficients continuous on the cores. -/
def toSlice (X : Set Y) (a : ι → ℂ → ℂ) (ha : ∀ i, ContinuousOn (a i) (F.core i)) :
    F.DensitySliceSpace X := fun i =>
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z : F.coreSlice X i => a i z)
    (((ha i).mono (fun _ hz => hz.1 : F.coreSlice X i ⊆ F.core i)).domRestrict) (F.exists_bound_core ha i).choose
    (fun z => (F.exists_bound_core ha i).choose_spec z z.2.1)

@[simp]
theorem toSlice_apply (X : Set Y) (a : ι → ℂ → ℂ) (ha : ∀ i, ContinuousOn (a i) (F.core i))
    (i : ι) (z : F.coreSlice X i) : F.toSlice X a ha i z = a i z :=
  rfl

theorem norm_toSlice_le [Fintype ι] (X : Set Y) (a : ι → ℂ → ℂ)
    (ha : ∀ i, ContinuousOn (a i) (F.core i)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ∀ z ∈ F.coreSlice X i, ‖a i z‖ ≤ C) : ‖F.toSlice X a ha‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hC).2 fun i =>
    (BoundedContinuousFunction.norm_le hC).2 fun z => h i z z.2

theorem norm_apply_le_norm [Fintype ι] {X : Set Y} (x : F.DensitySliceSpace X) (i : ι)
    (z : F.coreSlice X i) : ‖x i z‖ ≤ ‖x‖ :=
  (BoundedContinuousFunction.norm_coe_le_norm (x i) z).trans (norm_le_pi_norm x i)

/-! ### Smooth compactly supported functions and `∂̄` -/

/-- Smooth compactly supported functions on `Y`. -/
def smoothCompact (Y : Type*) [TopologicalSpace Y] [ChartedSpace ℂ Y] : Submodule ℂ (Y → ℂ) where
  carrier := {v | ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ v ∧ HasCompactSupport v}
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨contMDiff_const, HasCompactSupport.zero⟩
  smul_mem' c _ hv := ⟨(((contDiff_const (c := c)).mul contDiff_id :
    ContDiff ℝ ∞ (fun x : ℂ => c * x)).contMDiff.comp hv.1 :), hv.2.smul_left⟩

theorem mem_smoothCompact {v : Y → ℂ} :
    v ∈ smoothCompact Y ↔ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ v ∧ HasCompactSupport v :=
  Iff.rfl

variable [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

/-- The chart coefficients of a smooth function are smooth. -/
theorem ofFun_mem_smooth {v : Y → ℂ} (hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ v) :
    F.ofFun v ∈ F.smoothFormSpace 0 0 := by
  refine ⟨F.ofFun_mem v, fun j => ?_⟩
  have := isManifold_real_of_complex Y
  have hsymm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (F.chart j).symm (F.chart j).target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (F.chart_mem_atlas j))
  exact contMDiffOn_iff_contDiffOn.1 (hv.comp_contMDiffOn hsymm)

/-- `v ↦ ` the chart coefficients of `v`, as a linear map into smooth `(0,0)`-forms. -/
def ofFunL : smoothCompact Y →ₗ[ℂ] F.smoothFormSpace 0 0 where
  toFun v := ⟨F.ofFun v, F.ofFun_mem_smooth (mem_smoothCompact.1 v.2).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction of smooth forms to the core slices. -/
def toSliceL (X : Set Y) (p q : ℕ) : F.smoothFormSpace p q →ₗ[ℂ] F.DensitySliceSpace X where
  toFun a := F.toSlice X a fun i => (a.2.2 i).continuousOn.mono (F.core_subset_target i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `v ↦ (∂̄ v)|_X` on smooth compactly supported functions. -/
def dbarSlice (X : Set Y) : smoothCompact Y →ₗ[ℂ] F.DensitySliceSpace X :=
  (F.toSliceL X 0 1).comp (F.dbar.comp F.ofFunL)

theorem dbarSlice_apply (X : Set Y) (v : smoothCompact Y) (i : ι) (z : F.coreSlice X i) :
    F.dbarSlice X v i z =
      ((F.dbar ⟨F.ofFun v, F.ofFun_mem_smooth (mem_smoothCompact.1 v.2).1⟩ :
        F.smoothFormSpace 0 1) :
        ι → ℂ → ℂ) i z :=
  rfl

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ofFun_mem_smooth
#print axioms PLaplaceGenus.HolChartFamily.dbarSlice
