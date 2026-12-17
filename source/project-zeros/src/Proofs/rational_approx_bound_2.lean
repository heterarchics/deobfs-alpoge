module

public import Proofs.shear_matrix_equidistribution
public import Proofs.metric_approximation_bounds
public import Proofs.step_function_norm_bounds
public import Proofs.rat_approximation_projection

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem evaluation_bound_from_rational_approximation {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y : approximation_data_field_sieve_construction w Γ} {R D o : ℝ} (h : shift_invariance_bounds y R D o)
    (X : product_finite_type → Γ) (hX : uniform_random_variable X) : norm_from_origin (y.Y X) ≤ R + o := by
  obtain ⟨u, hu, hd⟩ := h X hX
  have h1 : norm_from_origin u ≤ R := lattice_element_bounds_and_evaluations.bound_implies_norm_leq w.A.mass (field_lifting_and_implicit_function.IsRat.step_function_radius_nonneg hu) hu.range
  have h2 := zmod_equidistribution_main.metric_approximation_bounds.norm_le_norm_add_dist (y.Y X) u
  rw [dist_comm] at h2
  linarith

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression
