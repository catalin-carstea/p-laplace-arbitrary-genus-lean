import SurfaceMorseEulerCharacteristic

noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold BigOperators

namespace PLaplaceGenus.SurfaceExtension

private theorem finsum_morse_sign_fibers {X : Type*} [Fintype X] (k : X → ℕ) :
    (∑ᶠ n : ℕ, (-1 : ℤ)^n * Nat.card {x : X // k x = n}) =
      ∑ x : X, (-1 : ℤ)^k x := by
  classical
  let s : Finset ℕ := Finset.univ.image k
  change ∑ᶠ n : ℕ, (-1 : ℤ)^n * Nat.card {x : X // k x = n} = _
  rw [finsum_eq_sum_of_support_subset _ (s := s)]
  · rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset X)) (t := s)
      (g := k) (fun x _ => Finset.mem_image_of_mem k (Finset.mem_univ x))
      (fun x => (-1 : ℤ)^k x)]
    apply Finset.sum_congr rfl
    intro n hn
    have hcard := Fintype.card_subtype (fun x : X => k x = n)
    rw [Nat.card_eq_fintype_card, hcard]
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  · intro n hn
    by_contra hns
    apply hn
    have : IsEmpty {x : X // k x = n} := ⟨fun x => hns
      (Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, x.2⟩)⟩
    simp

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

omit [T2Space M] [CompactSpace M] in
theorem Data.mfderiv_inclusion_surjective (d : Data M) (x : M) :
    Surjective (mfderiv HS (𝓡 2) d.inclusion x) :=
  LinearMap.injective_iff_surjective.mp (d.inclusion_mfderiv_injective x)

omit [T2Space M] [CompactSpace M] in
theorem Data.mem_criticalPoints_pullback_iff (d : Data M)
    (g : C^∞⟮𝓡 2, d.Space; 𝓘(ℝ), ℝ⟯) (x : M) :
    x ∈ criticalPoints HS (g ∘ d.inclusion) ↔
      d.inclusion x ∈ criticalPoints (𝓡 2) g := by
  change mfderiv HS 𝓘(ℝ) (g ∘ d.inclusion) x = 0 ↔
    mfderiv (𝓡 2) 𝓘(ℝ) g (d.inclusion x) = 0
  rw [mfderiv_comp x (g.contMDiff.mdifferentiableAt (by simp))
    (d.smooth_inclusion.mdifferentiableAt (by simp))]
  refine ⟨fun h => ContinuousLinearMap.ext fun v => ?_, fun h => by simp [h]⟩
  obtain ⟨w, rfl⟩ := d.mfderiv_inclusion_surjective x v
  exact DFunLike.congr_fun h w

/-- Sum the true ambient Morse indices at the critical points of the
restricted defining function, with its original bordered surface as carrier. -/
theorem Data.exists_morseEulerCharacteristic_eq_sum (d : Data M) :
    ∃ (hCW : FiniteCWType M) (g : C^∞⟮𝓡 2, d.Space; 𝓘(ℝ), ℝ⟯)
      (hfin : (criticalPoints HS (g ∘ d.inclusion)).Finite),
      IsMorse (𝓡 2) g ∧
      EqOn g d.signedDefiningFunction {x | time x ≤ d.a/2} ∧
      criticalPoints HS (g ∘ d.inclusion) ⊆ (𝓡∂ 2).interior M ∧
      let _ := hfin.fintype
      @eulerChar M _ hCW = ∑ x : criticalPoints HS (g ∘ d.inclusion),
        (-1 : ℤ)^manifoldMorseIndex (𝓡 2) g (d.inclusion x) := by
  classical
  obtain ⟨g,b,hb,hg,hregb,hreg,hbelow,hband,hgeq⟩ := d.exists_morseDefiningBand
  obtain ⟨hCW,hEuler⟩ := exists_finiteCWType_eulerChar_of_empty_lower_morseBand hg hb.le
    (hband.symm ▸ d.compact_inclusion) hregb hreg hbelow
  have hsub : range d.inclusion = {x | g x ≤ 0} := by
    rw [← hband]
    ext x
    refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
    by_contra hx
    have he : x ∈ g ⁻¹' Iic b := (lt_of_not_ge hx).le
    simp [hbelow] at he
  let _ := hCW
  let e := d.inclusion_embedding.toHomeomorph.trans (Homeomorph.setCongr hsub)
  let hCW' := e.finiteCWType
  let _ := hCW'
  let K : Set d.Space := criticalPoints (𝓡 2) g ∩ g ⁻¹' Ioc b 0
  have hKfin : K.Finite := (hg.finite_criticalPoints_inter d.compact_inclusion).subset fun x hx =>
    ⟨hx.1, hsub.symm ▸ hx.2.2⟩
  have hpre : d.inclusion ⁻¹' K = criticalPoints HS (g ∘ d.inclusion) := by
    ext x
    rw [d.mem_criticalPoints_pullback_iff]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have hx : g (d.inclusion x) ≤ 0 := (show d.inclusion x ∈ {z | g z ≤ 0} from
      hsub ▸ mem_range_self x)
    have hx' : b < g (d.inclusion x) := by
      by_contra hnot
      have hh : d.inclusion x ∈ g ⁻¹' Iic b := le_of_not_gt hnot
      simp [hbelow] at hh
    exact ⟨hx', hx⟩
  have hfin : (criticalPoints HS (g ∘ d.inclusion)).Finite :=
    hpre ▸ hKfin.preimage d.inclusion_embedding.injective.injOn
  refine ⟨hCW',g,hfin,hg,hgeq,?_,?_⟩
  · intro x hx
    by_contra hxi
    have hf : d.f x = 0 := by
      have hp := d.pos_iff x
      linarith [d.nonneg x, show ¬ 0 < d.f x from fun h => hxi (hp.mp h)]
    have hti : time (d.inclusion x) = 0 := hf
    have hgz : g (d.inclusion x) = 0 :=
      (hgeq (show time (d.inclusion x) ≤ d.a / 2 by rw [hti]; linarith [d.width_pos])).trans
        (by simp [Data.signedDefiningFunction, hti])
    have hcrit := (d.mem_criticalPoints_pullback_iff g x).mp hx
    have hs : Surjective (fun v => (mfderiv (𝓡 2) 𝓘(ℝ) g (d.inclusion x) v : ℝ)) := hreg _ hgz
    obtain ⟨v,hv⟩ := hs (1 : ℝ)
    have hz : mfderiv (𝓡 2) 𝓘(ℝ) g (d.inclusion x) = 0 := hcrit
    rw [hz] at hv
    exact zero_ne_one (show (0 : ℝ) = 1 from hv)
  · let _ := hKfin.fintype
    have hfib (n : ℕ) : Nat.card {x ∈ K | manifoldMorseIndex (𝓡 2) g x = n} =
        Nat.card {x : K // manifoldMorseIndex (𝓡 2) g x = n} :=
      Nat.card_congr
        { toFun := fun x => ⟨⟨x.1,x.2.1⟩,x.2.2⟩
          invFun := fun x => ⟨x.1.1,x.1.2,x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let f : M → ℤ := fun x => (-1 : ℤ)^manifoldMorseIndex (𝓡 2) g (d.inclusion x)
    let _ := hfin.fintype
    let ek : (criticalPoints HS (g ∘ d.inclusion)) ≃ K :=
      Equiv.ofBijective (fun x => ⟨d.inclusion x, show (x : M) ∈ d.inclusion ⁻¹' K from hpre.symm ▸ x.property⟩)
        ⟨fun x y h => Subtype.ext (d.inclusion_embedding.injective (congrArg Subtype.val h)), by
          intro x
          obtain ⟨y,hy⟩ := hsub.symm ▸ (show x.val ∈ {x | g x ≤ 0} from x.2.2.2)
          have hy' : y ∈ criticalPoints HS (g ∘ d.inclusion) := by
            rw [← hpre]
            change d.inclusion y ∈ K
            rw [hy]
            exact x.property
          exact ⟨⟨y,hy'⟩,Subtype.ext hy⟩⟩
    rw [e.eulerChar_eq, hEuler]
    change (∑ᶠ n : ℕ, (-1 : ℤ)^n * Nat.card {x ∈ K | manifoldMorseIndex (𝓡 2) g x = n}) =
      ∑ x : criticalPoints HS (g ∘ d.inclusion), f x
    simp only [hfib]
    rw [finsum_morse_sign_fibers]
    exact (ek.sum_comp _).symm

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_morseEulerCharacteristic_eq_sum
