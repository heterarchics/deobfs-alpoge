module

public import Proofs.graded_action_equivariance
public import Proofs.sieve_error_offset_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rat_point_height_bound : ∃ C : ℝ, 0 < C ∧ ∀ (h : masking_structure L) (supported_by_K_only : ℝ) (m0 : ℕ), entropy_admissibility h supported_by_K_only m0 →
    ∀ (p : place_type_measure_minkowski_constructions L) (s : galois_descent_data_galois_descent_heights h p) (x : h.W.M.F) (R B : ℝ), h.IsRat x R B → 1 ≤ R →
      norm_from_origin (proj_onto_set x) * (1 + h.normalized_log_norm_field_ext_galois_submodule p * s.edge_length) ≤ 1 →
        h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ x) s.def_height_bounds_and_constructions_3 ≤
          B + 1 + C * supported_by_K_only * R * Real.log (2 * R * (1 + h.normalized_log_norm_field_ext_galois_submodule p * s.edge_length)) ^ 2 := by
  classical
  obtain ⟨C, hC, hF⟩ := spectral_character_approximation.dense_embedding_data.sigma_height_lower_bound_uniform (L := L)
  refine ⟨C, hC, fun h supported_by_K_only m0 hL p s x R B hx hR aeval_homogeneous_scaling_span_integrality_transcendence => ?_⟩
  let e : ∀ q : place_type_measure_minkowski_constructions L, galois_descent_data_galois_descent_heights h q := fun q => ⟨[], by simp, by simp, by simp⟩
  let S : ∀ q : place_type_measure_minkowski_constructions L, dense_embedding_data h (construct_from_ext h.toExt) q := Function.update (fun q => (e q).constructed_extension_data) p s.constructed_extension_data
  have hSp : S p = s.constructed_extension_data := by simp [S]
  have h_log_height_bound : average_gap S {p} = h.normalized_log_norm_field_ext_galois_submodule p * s.edge_length := by
    simp [average_gap, hSp, galois_descent_data_galois_descent_heights.extension_len_equals_constant]
  have hHs : lattice_reindexing_linear_maps S {p} x = h.rat_integral_def x - h.normalized_log_norm_field_ext_galois_submodule p * s.sqrt_2 x := by
    simp only [lattice_reindexing_linear_maps, Finset.sum_singleton, hSp]
    rfl
  have hoff : s.sqrt_2 x = (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ x) s.def_height_bounds_and_constructions_3 := by
    have hc : x.is_rat_of = x := by
      unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
      rw [hx.mean, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
    simp only [galois_descent_data_galois_descent_heights.sqrt_2, hc]
  obtain ⟨h1, -⟩ := hF h supported_by_K_only m0 hL (construct_from_ext h.toExt) S {p} x R B hx hR (by rwa [h_log_height_bound])
  rw [hHs, h_log_height_bound] at h1
  have hB := hx.ht
  rw [← hoff]
  linarith

end spectral_character_approximation.matroid_extension
