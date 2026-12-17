module

public import Proofs.schmidt_mean_width

@[expose] public section

open Finset Filter Topology TopologicalSpace
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.convex_approximation_information_bounds

def witt_congruence_pair (δ : ℝ) (K K' : Set euclidean_plane) : Prop := ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ

private theorem closed_set_approximated_by_convex_is_convex {K : Set euclidean_plane} (hK : IsClosed K)
    (h : ∀ δ > 0, ∃ K' : Set euclidean_plane, Convex ℝ K' ∧ witt_congruence_pair δ K K' ∧ witt_congruence_pair δ K' K) : Convex ℝ K := by
  intro p hp q hq a b ha hb hab
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K', hc, h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', h_eq_q⟩ := h1 q hq
  obtain ⟨r, hr, h_r_le_r_prime⟩ := h2 _ (hc hp' hq' ha hb hab)
  refine ⟨r, hr, (dist_triangle _ (a • p' + b • q') _).trans_lt ?_⟩
  have h3 : dist (a • p + b • q) (a • p' + b • q') ≤ a * (ε / 3) + b * (ε / 3) := by
    refine (dist_add_add_le _ _ _ _).trans ?_
    rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    gcongr
  rw [← add_mul, hab] at h3
  linarith

theorem ultrafilter_limit_of_convex_compact_sets {ι : Type} (𝒰 : Ultrafilter ι) {L : Set euclidean_plane} (hL : IsCompact L) (has_unit_determinant_submatrix : ι → Set euclidean_plane)
    (h : ∀ i, (has_unit_determinant_submatrix i).Nonempty ∧ IsCompact (has_unit_determinant_submatrix i) ∧ Convex ℝ (has_unit_determinant_submatrix i) ∧ has_unit_determinant_submatrix i ⊆ L) :
    ∃ K : Set euclidean_plane, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), witt_congruence_pair δ K (has_unit_determinant_submatrix i) ∧ witt_congruence_pair δ (has_unit_determinant_submatrix i) K := by
  let C : ι → NonemptyCompacts euclidean_plane := fun i => ⟨⟨has_unit_determinant_submatrix i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨K, hKL, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds (𝒰.map C)
    (by rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]; exact Eventually.of_forall fun i => (h i).2.2.2)
  have box_extension_bound : ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), witt_congruence_pair δ K (has_unit_determinant_submatrix i) ∧ witt_congruence_pair δ (has_unit_determinant_submatrix i) K := fun δ hδ => by
    filter_upwards [Metric.tendsto_nhds.1 (show Tendsto C 𝒰 (𝓝 K) from hlim) δ hδ] with i hi
    rw [NonemptyCompacts.dist_eq] at hi
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (C i).nonempty K.nonempty
      (C i).isCompact.isBounded K.isCompact.isBounded
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hp hi hfin
      exact ⟨q, hq, by rw [dist_comm]; exact hpq.le⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (s := (C i : Set euclidean_plane)) hp hi hfin
      exact ⟨q, hq, hpq.le⟩
  refine ⟨K, ⟨K.nonempty, K.isCompact, closed_set_approximated_by_convex_is_convex K.isCompact.isClosed fun δ hδ => ?_, hKL⟩, box_extension_bound⟩
  obtain ⟨i, hi⟩ := (box_extension_bound δ hδ).exists
  exact ⟨has_unit_determinant_submatrix i, (h i).2.2.1, hi⟩

def convex_combination_toward_point (c : euclidean_plane) (τ : ℝ) (p : euclidean_plane) : euclidean_plane := (1 - τ) • p + τ • c

open Pointwise in
theorem measure_scaled_convex_combination {K : Set euclidean_plane} (hK : Bornology.IsBounded K) (kernel_nonzero_3 : K.Nonempty) (c : euclidean_plane) {τ : ℝ} (hτ : τ ≤ 1) :
    mean_width (convex_combination_toward_point c τ '' K) = (1 - τ) * mean_width K := by
  have e : convex_combination_toward_point c τ '' K = (1 - τ) • K + {τ • c} := by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]
    rfl
  rw [e, diameter_minkowski_sum (hK.smul₀ _) Bornology.isBounded_singleton kernel_nonzero_3.smul_set (Set.singleton_nonempty _),
    diameter_smul_indexed_norm_entropy_fiber_2 hK (sub_nonneg.2 hτ), diameter_singleton_zero, add_zero]

private theorem finite_subset_convex_hull_local_containment {K : Set euclidean_plane} (kernel_nonzero_3 : K.Nonempty) : ∃ (S : Set euclidean_plane) (c : euclidean_plane) (r : ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, ‖t • (p - q)‖ < r → t • (p - q) + c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, h_deformation, hind⟩ := exists_affineIndependent ℝ euclidean_plane K
  have hfin : S.Finite := (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance
  have hS : S.Nonempty := by
    rw [← affineSpan_nonempty ℝ, h_deformation, affineSpan_nonempty]
    exact kernel_nonzero_3
  obtain ⟨_, c, hc, -⟩ := (hS.mono (subset_convexHull ℝ S)).intrinsicInterior (convex_convexHull ℝ S)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  have hK : K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, h_deformation]
    exact subset_affineSpan ℝ K
  refine ⟨S, c, r, hfin, hSK, interior_subset (s := Subtype.val ⁻¹' _) hc, hr, fun p hp q hq t ht => ?_⟩
  refine @hball ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hK hp) (hK hq) c.2⟩ ?_
  simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]

theorem compact_convex_finite_finset_covering {K : Set euclidean_plane} (kernel_nonzero_3 : K.Nonempty) (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset euclidean_plane, S.Nonempty ∧ (S : Set euclidean_plane) ⊆ K ∧
      convex_combination_toward_point c τ '' K ⊆ convexHull ℝ (S : Set euclidean_plane) := by
  obtain ⟨S₀, c, r, h_containment, h_regulator_bound, hc₀, hr, hball⟩ := finite_subset_convex_hull_local_containment kernel_nonzero_3
  refine ⟨c, convexHull_min h_regulator_bound hc hc₀, fun τ hτ hτ1 => ?_⟩
  obtain ⟨N, noetherian_factorization, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ * r) (by positivity)
  have h_flat_inequality : ∀ p ∈ K, ∃ q ∈ N, dist p q < τ * r := fun p hp => by simpa using hcover hp
  refine ⟨(h_containment.union hfin).toFinset, ?_, ?_, ?_⟩
  · obtain ⟨q, hq, -⟩ := h_flat_inequality _ kernel_nonzero_3.choose_spec
    exact ⟨q, by simp [hq]⟩
  · simpa using ⟨h_regulator_bound, noetherian_factorization⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpq⟩ := h_flat_inequality p hp
    rw [Set.Finite.coe_toFinset]
    have h_j_bound_2 : ‖((1 - τ) / τ) • (p - q)‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 hτ1) hτ.le), ← dist_eq_norm,
        div_mul_eq_mul_div, div_lt_iff₀ hτ]
      nlinarith [dist_nonneg (x := p) (y := q)]
    have hmem := convex_convexHull ℝ (S₀ ∪ N) (subset_convexHull ℝ _ (Or.inr hq))
      (convexHull_mono Set.subset_union_left (hball p hp q (noetherian_factorization hq) _ h_j_bound_2)) (sub_nonneg.2 hτ1) hτ.le
      (sub_add_cancel 1 τ)
    convert hmem using 1
    rw [convex_combination_toward_point, smul_add, smul_smul, mul_div_cancel₀ _ hτ.ne']
    module

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.convex_approximation_information_bounds
