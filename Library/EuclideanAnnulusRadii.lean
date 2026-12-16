import PlanarLocalIndexLocal
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PLaplaceGenus

/-- A compact set inside a chart disk and a cutoff vanishing near the center
admit nested inner/outer radii suited to the annular index formula. -/
theorem exists_euclidean_annulus_radii_of_compact_support
    {K : Set (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hK : IsCompact K) (hp : p ∈ K)
    (hKR : K ⊆ ball p R) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ∀ᶠ z in 𝓝 p, ψ z = 0) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < R ∧
      K ⊆ ball p b ∧ (∀ z, dist z p ≤ a → ψ z = 0) := by
  have hR : 0 < R := by simpa using (mem_ball.mp (hKR hp))
  obtain ⟨q, hqK, hmax⟩ := hK.exists_isMaxOn ⟨p, hp⟩ (continuous_id.dist continuous_const).continuousOn
  have hqR : dist q p < R := mem_ball.mp (hKR hqK)
  obtain ⟨δ, hδ, hδψ⟩ := nhds_basis_closedBall.mem_iff.mp hψ
  let b := (dist q p + R) / 2
  have hb : 0 < b := by dsimp [b]; linarith [dist_nonneg (x := q) (y := p)]
  have hbR : b < R := by dsimp [b]; linarith
  have hqb : dist q p < b := by dsimp [b]; linarith
  let a := min (δ / 2) (b / 2)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have hab : a < b := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨a, b, ha, hab, hbR, ?_, ?_⟩
  · intro z hz
    exact mem_ball.mpr (lt_of_le_of_lt (hmax hz) hqb)
  · intro z hz
    apply hδψ
    apply mem_closedBall.mpr
    exact hz.trans (le_trans (min_le_left _ _) (by linarith))

#print axioms exists_euclidean_annulus_radii_of_compact_support
end PLaplaceGenus
