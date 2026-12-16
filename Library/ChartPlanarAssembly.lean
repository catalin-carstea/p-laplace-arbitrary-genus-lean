import DegeneratePhaseSurfaceChart
import SurfaceCGO
import CauchyOperatorInverse
import CauchyParametrixData
import ChartPlanarLocal

/-!
# Per-chart planar data for the CGO datum `q a`

* `cgoPotential_eq_zero_of_notMem` : the Liouville potential of `S` vanishes where `S = 1` near.
* `chartPlanarData_of_critOrder` : for a conformal factor `S` equal to `1` off a compact
  `L ⊆ interior X`, an amplitude `a` holomorphic in the charts, and a phase `Φ` whose chart
  readings have, at every core point over `L`, a critical point of order `≤ D` at most
  (`CritOrderLE`), the datum `q a` (`q` the Liouville potential of `S`) has per-chart planar data
  (`ChartPlanarData`) with exponent `D`, in every chart.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Topology ContDiff

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

open DegeneratePhase

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι}

/-- The Liouville potential of `S` vanishes at chart points over the open set where `S = 1`. -/
theorem cgoPotential_eq_zero_of_notMem {S : Y → ℝ} {L : Set Y} (hL : IsClosed L)
    (h1 : ∀ y ∉ L, S y = 1) {j : ι} {z : ℂ} (hz : z ∈ (F.chart j).target)
    (hzL : (F.chart j).symm z ∉ L) : F.cgoPotential S j z = 0 := by
  have hO : IsOpen ((F.chart j).target ∩ (F.chart j).symm ⁻¹' Lᶜ) :=
    (F.chart j).isOpen_inter_preimage_symm hL.isOpen_compl
  have hone : ∀ u ∈ (F.chart j).target ∩ (F.chart j).symm ⁻¹' Lᶜ, F.cgoReading S j u = 1 :=
    fun u hu => by simp [cgoReading, h1 _ hu.2]
  have hbar : dzbar (F.cgoReading S j) =ᶠ[𝓝 z] fun _ => 0 := by
    refine Filter.eventually_of_mem (hO.mem_nhds ⟨hz, hzL⟩) fun u hu => ?_
    have hev : F.cgoReading S j =ᶠ[𝓝 u] fun _ => 1 :=
      Filter.eventually_of_mem (hO.mem_nhds hu) hone
    rw [dzbar_congr hev]
    simp [dzbar]
  rw [cgoPotential, dz_congr hbar]
  simp [dz]

variable [Fintype ι] [T2Space Y]

/-- **Per-chart planar data for the CGO datum `q a`.** -/
theorem chartPlanarData_of_critOrder {X : Set Y} (hX : IsCompact X) {Φ : Y → ℂ} {D : ℝ}
    {S : Y → ℝ} {aY : Y → ℂ}
    (hS : ∀ j, ContDiffOn ℝ ∞ (fun w => S ((F.chart j).symm w)) (F.chart j).target)
    (hSpos : ∀ y, 0 < S y)
    (ha : ∀ j, DifferentiableOn ℂ (F.ofFun aY j) (F.chart j).target)
    {L : Set Y} (hL : IsCompact L) (hLX : L ⊆ interior X) (hL1 : ∀ y ∉ L, S y = 1)
    (hD : 1 ≤ D)
    (hcrit : ∀ i, ∀ z ∈ F.core i, (F.chart i).symm z ∈ L →
      CritOrderLE (F.phaseChart Φ i) z D) (i : ι) :
    Nonempty (F.ChartPlanarData X Φ
      (sliceExt (sliceRestr' F hX (F.cgoPotential S) * sliceRestr' F hX (F.ofFun aY))) D i) := by
  set e := F.chart i with he
  set q := F.cgoPotential S i with hq
  set a := F.ofFun aY i with hadef
  have hT : IsOpen e.target := e.open_target
  have hqs : ContDiffOn ℝ ∞ q e.target := contDiffOn_cgoPotential hS hSpos i
  have has : ContDiffOn ℝ ∞ a e.target :=
    ((ha i).contDiffOn hT).restrict_scalars ℝ
  -- the compact set `Z` of core points over `L`
  set Z := F.core i ∩ e.symm ⁻¹' L with hZdef
  have hZc : IsClosed Z :=
    (e.continuousOn_symm.mono (F.core_subset_target i)).preimage_isClosed_of_isClosed
      (F.isCompact_core i).isClosed hL.isClosed
  have hZ : IsCompact Z := (F.isCompact_core i).of_isClosed_subset hZc inter_subset_left
  -- the open set of good chart points over `interior X`
  set G := {z | (z ∈ e.target ∩ e.symm ⁻¹' interior X) ∧ CritOrderLE (F.phaseChart Φ i) z D}
    with hGdef
  have hOX : IsOpen (e.target ∩ e.symm ⁻¹' interior X) :=
    e.isOpen_inter_preimage_symm isOpen_interior
  have hG : IsOpen G := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    exact Filter.mem_of_superset (Filter.inter_mem (hOX.mem_nhds hz.1)
      (critOrderLE_eventually hD hz.2)) fun u hu => ⟨hu.1, hu.2⟩
  have hZG : Z ⊆ G := fun z hz =>
    ⟨⟨F.core_subset_target i hz.1, hLX hz.2⟩,
      hcrit i z hz.1 hz.2⟩
  obtain ⟨V, hVo, hZV, hVG, hVc⟩ := exists_open_between_and_isCompact_closure hZ hG hZG
  set K := closure V with hKdef
  have hKT : K ⊆ e.target := fun z hz => (hVG hz).1.1
  obtain ⟨χ, hχ, -, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞))
    hVo.isClosed_compl hZc (disjoint_compl_left_iff_subset.2 hZV)
  -- the datum
  classical
  let w : ℂ → ℂ := fun z => if z ∈ e.target then (χ z : ℂ) * (q z * a z) else 0
  have hwK : ∀ z, z ∉ K → w z = 0 := by
    intro z hz
    have : χ z = 0 := (hχ0 z).1 fun h => hz (subset_closure h)
    simp only [w, this, Complex.ofReal_zero, zero_mul, ite_self]
  have hw0 : ∀ z, z ∉ K → w =ᶠ[𝓝 z] fun _ => 0 := fun z hz =>
    Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hz) fun u hu => hwK u hu
  have hwT : ∀ z ∈ e.target, w =ᶠ[𝓝 z] fun u => (χ u : ℂ) * (q u * a u) := fun z hz =>
    Filter.eventually_of_mem (hT.mem_nhds hz) fun u hu => by simp only [w, hu, ite_true]
  have hwsmooth : ContDiff ℝ ∞ w := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ K
    · have hzT := hKT hz
      refine ContDiffAt.congr_of_eventuallyEq ?_ (hwT z hzT)
      exact ((Complex.ofRealCLM.contDiff.comp hχ).contDiffAt).mul
        ((hqs.contDiffAt (hT.mem_nhds hzT)).mul (has.contDiffAt (hT.mem_nhds hzT)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hw0 z hz)
  have hwsupp : HasCompactSupport w := HasCompactSupport.intro hVc hwK
  obtain ⟨Mw, hMw⟩ := hwsmooth.continuous.bounded_above_of_compact_support hwsupp
  have hdzc : Continuous (dz w) := by
    rw [← continuousOn_univ]
    exact (contDiffOn_dz (hwsmooth.contDiffOn (s := univ)) isOpen_univ).continuousOn
  have hdzsupp : HasCompactSupport (dz w) := HasCompactSupport.intro hVc fun z hz => by
    rw [dz_congr (hw0 z hz)]
    simp [dz]
  obtain ⟨Mw', hMw'⟩ := hdzc.bounded_above_of_compact_support hdzsupp
  obtain ⟨P, c, hc, hcrit'⟩ := exists_crit_bounds (φ := F.phaseChart Φ i) hVc
    fun z hz => (hVG hz).2
  -- agreement on the core slice
  have hcont : ∀ g : ι → ℂ → ℂ, (∀ j, ContinuousOn (g j) (F.chart j).target) →
      ∀ j, ContinuousOn (g j) (F.coreSlice X j) := fun g hg j =>
    (hg j).mono fun z hz => F.core_subset_target j hz.1
  have hqc := hcont (F.cgoPotential S) fun j => (contDiffOn_cgoPotential hS hSpos j).continuousOn
  have hac := hcont (F.ofFun aY) fun j => (ha j).continuousOn
  refine ⟨⟨w, K, P, c, Mw, Mw', hVc,
    fun z hz => ⟨(hVG hz).1.1, interior_subset (hVG hz).1.2⟩,
    hwsmooth, hwK, hMw, hMw', hc, hcrit', ?_⟩⟩
  intro z hz
  rw [sliceExt_of_mem _ hz, sliceRestr'_eq hX hqc, sliceRestr'_eq hX hac]
  simp only [Pi.mul_apply, FunLike.coe_mul, sliceRestr_apply]
  have hzT : z ∈ e.target := F.core_subset_target i hz.1
  simp only [w, hzT, ite_true]
  by_cases hzL : e.symm z ∈ L
  · rw [(hχ1 z).1 ⟨hz.1, hzL⟩]
    simp [q, a]
  · have : q z = 0 := cgoPotential_eq_zero_of_notMem hL.isClosed hL1 hzT hzL
    simp [q, this]

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.cgoPotential_eq_zero_of_notMem
#print axioms PLaplaceGenus.HolChartFamily.chartPlanarData_of_critOrder
