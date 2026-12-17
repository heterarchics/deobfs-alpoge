module

public import Proofs.mean_width_properties

@[expose] public section

open Finset Filter Topology TopologicalSpace
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.convex_approximation_information_bounds

def witt_congruence_pair (δ : ℝ) (K K' : Set grid_pair) : Prop := ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ

private theorem closed_set_convex_via_approximation {K : Set grid_pair} (hK : IsClosed K)
    (h : ∀ δ > 0, ∃ K' : Set grid_pair, Convex ℝ K' ∧ witt_congruence_pair δ K K' ∧ witt_congruence_pair δ K' K) : Convex ℝ K := by
  intro p hp q hq a b ha hb hab
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K', hK', h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', h_eq_q⟩ := h1 q hq
  obtain ⟨z, hz, h_extra_45⟩ := h2 _ (hK' hp' hq' ha hb hab)
  have hd := dist_add_add_le (a • p) (b • q) (a • p') (b • q')
  rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hd
  have hT := dist_triangle (a • p + b • q) (a • p' + b • q') z
  obtain rfl : b = 1 - a := by linarith
  exact ⟨z, hz, by nlinarith [mul_le_mul_of_nonneg_left hpp ha, mul_le_mul_of_nonneg_left h_eq_q hb]⟩

theorem ultrafilter_limit_convex_set {ι : Type} (𝒰 : Ultrafilter ι) {L : Set grid_pair} (hL : IsCompact L)
    (has_unit_determinant_submatrix : ι → Set grid_pair)
    (h : ∀ i, (has_unit_determinant_submatrix i).Nonempty ∧ IsCompact (has_unit_determinant_submatrix i) ∧ Convex ℝ (has_unit_determinant_submatrix i) ∧ has_unit_determinant_submatrix i ⊆ L) :
    ∃ K : Set grid_pair, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), witt_congruence_pair δ K (has_unit_determinant_submatrix i) ∧ witt_congruence_pair δ (has_unit_determinant_submatrix i) K := by
  let f : ι → NonemptyCompacts grid_pair := fun i => ⟨⟨has_unit_determinant_submatrix i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨C, orbit_separation, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds
    (𝒰.map f) (le_principal_iff.2 (mem_map.2 (univ_mem' fun i => (h i).2.2.2)))
  have key : ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), witt_congruence_pair δ C (has_unit_determinant_submatrix i) ∧ witt_congruence_pair δ (has_unit_determinant_submatrix i) C := by
    intro δ hδ
    filter_upwards [hlim (Metric.ball_mem_nhds C hδ)] with i hi
    have hd : Metric.hausdorffDist (has_unit_determinant_submatrix i) C < δ := hi
    have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (h i).1 C.nonempty
      (h i).2.1.isBounded C.isCompact.isBounded
    exact ⟨fun p hp => (Metric.exists_dist_lt_of_hausdorffDist_lt' hp hd fin).imp
      fun q h => ⟨h.1, (dist_comm p q).trans_le h.2.le⟩,
      fun p hp => (Metric.exists_dist_lt_of_hausdorffDist_lt hp hd fin).imp
        fun q h => ⟨h.1, h.2.le⟩⟩
  exact ⟨C, ⟨C.nonempty, C.isCompact, closed_set_convex_via_approximation C.isCompact.isClosed fun δ hδ =>
    let ⟨i, hi⟩ := (key δ hδ).exists; ⟨has_unit_determinant_submatrix i, (h i).2.2.1, hi⟩, orbit_separation⟩, key⟩

def special_vector_sum_or_zero (c : grid_pair) (τ : ℝ) (p : grid_pair) : grid_pair := (1 - τ) • p + τ • c

open Pointwise in
theorem measure_scaling_convex_combination {K : Set grid_pair} (hK : Bornology.IsBounded K) (kernel_nonzero : K.Nonempty) (c : grid_pair)
    {τ : ℝ} (hτ : τ ≤ 1) :
    mean_width (special_vector_sum_or_zero c τ '' K) = (1 - τ) * mean_width K := by
  have h_zero_locus_prop : special_vector_sum_or_zero c τ '' K = (1 - τ) • K + {τ • c} := by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]; rfl
  rw [h_zero_locus_prop, diameter_add_add (hK.smul₀ _) Bornology.isBounded_singleton kernel_nonzero.smul_set
    (Set.singleton_nonempty _), diameter_smul_indexed_norm_entropy_fiber_3 hK (by linarith), singleton_zero_2, add_zero]

private theorem finite_subset_convex_hull_localization {K : Set grid_pair} (kernel_nonzero : K.Nonempty) : ∃ (S : Set grid_pair) (c : grid_pair) (r : ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, ‖t • (p - q)‖ < r → t • (p - q) + c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, h_deformation, hind⟩ := exists_affineIndependent ℝ grid_pair K
  have nonempty_set : S.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => by
    obtain ⟨p, hp⟩ := kernel_nonzero
    simpa [← h_deformation, h] using subset_affineSpan ℝ K hp
  obtain ⟨c, hc⟩ := (intrinsicInterior_nonempty (convex_convexHull ℝ S)).2 nonempty_set.convexHull
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  have hKA : K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, h_deformation]; exact subset_affineSpan ℝ K
  refine ⟨S, y, r, (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance, hSK,
    by have := interior_subset hy; exact this, hr, fun p hp q hq t ht => ?_⟩
  exact hball (a := ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hKA hp) (hKA hq) y.2⟩)
    (by simpa [Subtype.dist_eq, dist_eq_norm] using ht)

theorem compact_convex_finite_hull_cover {K : Set grid_pair} (kernel_nonzero : K.Nonempty) (hK : IsCompact K)
    (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset grid_pair, S.Nonempty ∧ (S : Set grid_pair) ⊆ K ∧
      special_vector_sum_or_zero c τ '' K ⊆ convexHull ℝ (S : Set grid_pair) := by
  obtain ⟨S₀, c, r, h_regulator_bound, h_containment, hc₀, hr, hS⟩ := finite_subset_convex_hull_localization kernel_nonzero
  refine ⟨c, convexHull_min h_containment hc hc₀, fun τ hτ hτ1 => ?_⟩
  obtain ⟨N, noetherian_factorization, hN, hcov⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ * r) (by positivity)
  refine ⟨hN.toFinset ∪ h_regulator_bound.toFinset, by simpa using Or.inr (convexHull_nonempty_iff.1 ⟨c, hc₀⟩),
    by simpa using Set.union_subset noetherian_factorization h_containment, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
  rw [Metric.mem_ball] at hpq
  have ht : 0 ≤ (1 - τ) / τ := div_nonneg (by linarith) hτ.le
  have h_embed_fixed : τ * ((1 - τ) / τ) = 1 - τ := by field_simp
  have hw := hS p hp q (noetherian_factorization hq) ((1 - τ) / τ) (by
    rw [norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm]
    nlinarith [mul_le_mul_of_nonneg_left hpq.le ht, mul_pos hτ hr,
      (by field_simp : (1 - τ) / τ * (τ * r) = (1 - τ) * r)])
  have heq : special_vector_sum_or_zero c τ p = (1 - τ) • q + τ • (((1 - τ) / τ) • (p - q) + c) := by
    rw [special_vector_sum_or_zero, smul_add, smul_smul, h_embed_fixed, smul_sub]; abel
  rw [heq]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp [hq]))
    (convexHull_mono (by simp) hw) (by linarith) hτ.le
    (by ring)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.convex_approximation_information_bounds
