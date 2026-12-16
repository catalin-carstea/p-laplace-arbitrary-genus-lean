import BoundaryNaturalShearPointwise
import BoundaryShearReflectedDistortion
import WeakNaturalTraceShearFullChain

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev F := WithLp 2 (ℝ × ℝ)
local notation "Vol" => (volume : Measure F)
private abbrev N₀ : F := WithLp.toLp 2 (1, 0)
private abbrev N₁ : F := WithLp.toLp 2 (0, 1)

private theorem normalPlane_inner_N₀ (x : F) : inner ℝ x N₀ = x.fst := by
  simp [N₀, WithLp.prod_inner_apply]

private theorem normalPlane_inner_N₁ (x : F) : inner ℝ x N₁ = x.snd := by
  simp [N₁, WithLp.prod_inner_apply]

set_option maxHeartbeats 3000000 in
/-- A Sobolev shear of a planar natural field inherits its signed
distortion inequality when the varying parameter depends tangentially. -/
theorem exists_ae_boundaryNaturalDistortion_shear
    {s M L K C : ℝ} (hs : 0 ≤ s) (hM : 0 < M) (hL : 0 ≤ L) (hK : 0 < K) (hC : 0 ≤ C)
    {Ω : Opens F} {B n t : F → ℝ} {GN GT GG : F → F} {DB : F → F →L[ℝ] ℝ}
    (hB : ContinuousOn B Ω) (hn : ContinuousOn n Ω)
    (hDB : HasWeakFDerivOn Vol Ω B DB)
    (hDN : HasWeakFDerivOn Vol Ω n (fun x => innerSL ℝ (GN x)))
    (hDG : HasWeakFDerivOn Vol Ω (fun x => naturalTraceGraph hs (B x) (n x)) (fun x => innerSL ℝ (GG x)))
    (hDB₂ : MemLp DB 2 ((Vol).restrict (Ω : Set F)))
    (hGN₂ : MemLp GN 2 ((Vol).restrict (Ω : Set F)))
    (hG₂ : MemLp (fun x => naturalTraceGraph hs (B x) (n x)) 2 ((Vol).restrict (Ω : Set F)))
    (hGG₂ : MemLp GG 2 ((Vol).restrict (Ω : Set F)))
    (hB₀ : ∀ᵐ x ∂(Vol).restrict (Ω : Set F), |B x| < M ∧ DB x N₀ = 0 ∧ |DB x N₁| ≤ L)
    (hI : ∀ᵐ x ∂(Vol).restrict (Ω : Set F), boundaryNaturalDistortion K C (n x) (t x) (GN x) (GT x)) :
    ∃ K' C' : ℝ, 0 < K' ∧ 0 ≤ C' ∧
      ∀ᵐ x ∂(Vol).restrict (Ω : Set F),
        boundaryNaturalDistortion K' C' (n x) (t x - naturalTraceGraph hs (B x) (n x))
          (GN x) (GT x - GG x) := by
  let L₀ := (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ)
  have hChain := ae_weakFDeriv_naturalTraceGraph_comp hs hB hn hDB hDN hDB₂
    (L₀.comp_memLp' hGN₂) hDG hG₂ (L₀.comp_memLp' hGG₂)
  obtain ⟨K', C', hK', hC', hdist⟩ :=
    exists_naturalTraceGraph_shear_distortion hs hM hL hK hC
  refine ⟨K', C', hK', hC', ?_⟩
  filter_upwards [hChain, hB₀, hI] with x hx hbx hIx
  let G := fun q : ℝ × ℝ => naturalTraceGraph hs q.1 q.2
  let P := if (B x, n x) = 0 then 0 else fderiv ℝ G (B x, n x)
  let gn := P (0, 1)
  let gb := P (1, 0)
  have hbds : |gn| ≤ s / 2 ∧
      |gb| ≤ ((1 + s / 2) * (1 + s) * (2 + 2 * M) ^ s) * (1 + |n x|) := by
    by_cases h : (B x, n x) = 0
    · simp only [gn, gb, P, ite_eq_left h, zero_apply, abs_zero]
      constructor <;> positivity
    · simpa only [gn, gb, P, ite_eq_right h, G] using naturalTraceGraph_fderiv_bounds hs hbx.1
  have hE (v : F) : inner ℝ (GG x) v = gb * DB x v + gn * inner ℝ (GN x) v :=
    congrArg (fun T : F →L[ℝ] ℝ => T v) hx
  have hE₀ := hE N₀
  have hE₁ := hE N₁
  rw [normalPlane_inner_N₀, normalPlane_inner_N₀, hbx.2.1, mul_zero, zero_add] at hE₀
  rw [normalPlane_inner_N₁, normalPlane_inner_N₁] at hE₁
  have hcoord : (GN x).fst ^ 2 + (GN x).snd ^ 2 + (-(GT x).fst) ^ 2 + (-(GT x).snd) ^ 2 ≤
      K * ((GN x).fst * -(GT x).snd - (GN x).snd * -(GT x).fst) +
      C * (1 + |n x| + |t x|) ^ 2 := by
    unfold boundaryNaturalDistortion at hIx
    convert hIx using 1 <;> ring
  have hD := hdist (B x) (n x) (t x) (GN x).fst (GN x).snd (-(GT x).fst) (-(GT x).snd)
    gn gb (DB x N₁) hbx.1 hbds.1 hbds.2 hbx.2.2 hcoord
  dsimp only at hD
  unfold boundaryNaturalDistortion
  simp only [WithLp.sub_fst, WithLp.sub_snd, hE₀, hE₁]
  convert hD using 1 <;> ring

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_ae_boundaryNaturalDistortion_shear
