import HolomorphicInterpolation

/-!
# Fiber disks: the Lemma 4 amplitude

The amplitude choice of Lemma 13 at a point `p`: a function holomorphic near the compact set `X`
of the Riemann surface `Y`, equal to `1` at the image of `p` and to `0` at the images of the other
(finitely many) points of the fiber `f⁻¹(f p)`. It is Lemma 4 (`exists_holomorphic_jets`) with
jets of order `0`.

* `HolChartFamily.exists_holomorphic_amplitude` : `a y₀ = 1`, `a = 0` on `S \ {y₀}` for a finite
  `S ⊆ X`.
* `HolChartFamily.exists_holomorphic_amplitude_fiber` : the pull-back form along an injective
  `e : M → Y` with values in `X` (e.g. the push-in `toY`): `‖aY (e p)‖ = 1` and `aY (e x) = 0` for
  the other points `x` of a finite fiber `f⁻¹(f p)`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι}
  [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] [ConnectedSpace Y] [Fintype ι]

/-- **Lemma 4 with jets of order `0`.** A function holomorphic on an open `V ⊇ X`, equal to `1`
at `y₀ ∈ S` and vanishing at the other points of the finite set `S ⊆ X`. -/
theorem exists_holomorphic_amplitude {K Ω X : Set Y} (hK : IsCompact K) (hKc : (Kᶜ).Nonempty)
    (hF : F.covers K) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ interior K) (hΩc : IsPreconnected Ω)
    (hXΩ : X ⊆ Ω) (hX : (Ω \ X).Nonempty) {S : Set Y} (hS : S.Finite) (hSX : S ⊆ X) {y₀ : Y}
    (hy₀ : y₀ ∈ S) :
    ∃ (a : Y → ℂ) (V : Set Y), IsOpen V ∧ X ⊆ V ∧ V ⊆ Ω ∧ (∀ y ∈ V, F.HolAt a y) ∧
      a y₀ = 1 ∧ ∀ y ∈ S, y ≠ y₀ → a y = 0 := by
  classical
  obtain ⟨n, e, he⟩ := hS.fin_embedding
  have hmem : ∀ l, e l ∈ S := fun l => by rw [← he]; exact mem_range_self l
  have hsrc : ∀ l, ∃ j, e l ∈ (F.chart j).source := by
    intro l
    have hK' : e l ∈ K := interior_subset (hΩK (hXΩ (hSX (hmem l))))
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hF hK')
    exact ⟨j, F.coreSet_subset_source j hj⟩
  choose jdx hjdx using hsrc
  set g : Fin n → ℂ → ℂ := fun l _ => if e l = y₀ then 1 else 0
  obtain ⟨a, V, hVo, hXV, hVΩ, hhol, hjet⟩ := exists_holomorphic_jets hK hKc hF hΩ hΩK hΩc hXΩ
    hX (fun l => e l) e.injective (fun l => hSX (hmem l)) jdx hjdx 0 g
    (fun l => differentiable_const _)
  have hval : ∀ l, a (e l) = if e l = y₀ then 1 else 0 := by
    intro l
    obtain ⟨h, -, hev⟩ := hjet l
    have h0 := hev.self_of_nhds
    rw [(F.chart (jdx l)).left_inv (hjdx l), sub_self, zero_pow (by norm_num), zero_mul,
      add_zero] at h0
    exact h0
  refine ⟨a, V, hVo, hXV, hVΩ, hhol, ?_, ?_⟩
  · have : y₀ ∈ range e := by rw [he]; exact hy₀
    obtain ⟨l, hl⟩ := this
    rw [← hl, hval l]; simp [hl]
  · intro y hy hne
    have : y ∈ range e := by rw [he]; exact hy
    obtain ⟨l, rfl⟩ := this
    rw [hval l]; simp [hne]

/-- **The Lemma 4 amplitude along a finite fiber**, pulled back along an injective
`e : M → Y` with values in `X`. -/
theorem exists_holomorphic_amplitude_fiber {M : Type*} {K Ω X : Set Y} (hK : IsCompact K)
    (hKc : (Kᶜ).Nonempty) (hF : F.covers K) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ interior K)
    (hΩc : IsPreconnected Ω) (hXΩ : X ⊆ Ω) (hX : (Ω \ X).Nonempty) {e : M → Y}
    (he : Injective e) (heX : ∀ x, e x ∈ X) {f : M → ℂ} {p : M}
    (hfin : {x | f x = f p}.Finite) :
    ∃ (aY : Y → ℂ) (V : Set Y), IsOpen V ∧ X ⊆ V ∧ V ⊆ Ω ∧ (∀ y ∈ V, F.HolAt aY y) ∧
      ‖aY (e p)‖ = 1 ∧ ∀ x, f x = f p → x ≠ p → aY (e x) = 0 := by
  obtain ⟨a, V, hVo, hXV, hVΩ, hhol, h1, h0⟩ := exists_holomorphic_amplitude hK hKc hF hΩ hΩK
    hΩc hXΩ hX (hfin.image e) (by rintro _ ⟨x, -, rfl⟩; exact heX x)
    (mem_image_of_mem e (show f p = f p from rfl))
  refine ⟨a, V, hVo, hXV, hVΩ, hhol, by rw [h1, norm_one], fun x hx hxp => ?_⟩
  exact h0 _ (mem_image_of_mem e hx) (he.ne hxp)

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.exists_holomorphic_amplitude
#print axioms PLaplaceGenus.HolChartFamily.exists_holomorphic_amplitude_fiber
