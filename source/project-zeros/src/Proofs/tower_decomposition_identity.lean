module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.independent_pairing_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}


theorem tower_decomposition_identity (h_cell_distance_bound_2 : structure_with_cell_distance_bound w sc q (fun m μ => min (a m μ) θ)) (h_shifted_approx_struct : structure_with_cell_distance_bound w sc q' (fun m μ => a m μ - θ))
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    preserves_truncation Z (h_cell_distance_bound_2.Y Z ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' ⊞₂ h_shifted_approx_struct.Y X') = h_cell_distance_bound_2.Y Z := by
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := uniform_random_variable.fst_2 h_subset_4
  have hX' : uniform_random_variable X' := uniform_random_variable.snd h_subset_4
  have hI : Indep Z X' := uniform_random_variable.indep_2 h_subset_4
  have hx : stabilizer_of_coloring Z (h_cell_distance_bound_2.Y Z) := h_cell_distance_bound_2.fix Z one_point_weighted_sum_probabilistic_independence_bounds
  have h_alpha_coord_eq : is_nonpositive_on_special_set (h_cell_distance_bound_2.Y Z) := zero_norm_implies_special_property (h_cell_distance_bound_2.mean Z one_point_weighted_sum_probabilistic_independence_bounds)
  have hy : stabilizer_of_coloring X' (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') := (fixed_set_of_cocycle_nonempty_closed X').1.smul θ _ (W_Z_satisfies_predicate hX'.1)
  have hz : stabilizer_of_coloring X' (h_shifted_approx_struct.Y X') := h_shifted_approx_struct.fix X' hX'
  have h_weight_cond : is_nonpositive_on_special_set (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' ⊞₂ h_shifted_approx_struct.Y X') :=
    zero_norm_implies_special_property (by rw [op_commutativity]; exact perturbed_mean_is_zero θ id h_shifted_approx_struct.toapproximation_data_field_sieve_construction X' hX')
  rw [indep_addition_associative hI h_alpha_coord_eq hx hy hz, op_commutativity,
    projection_ignores_independent_summand hI.symm (fun _ _ e => e) h_weight_cond ((fixed_set_of_cocycle_nonempty_closed X').1.box _ hy _ hz) hx]
  exact katet_metric_space.proj_of_mem_eq_self ((fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2) hx

end spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance
