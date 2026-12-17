module

public import Proofs.filtration_measure_construction
public import Proofs.lattice_pairing_reduction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_and_height_bounds.energy_increment_sigma_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sup_2 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
    ∀ u' : E.w.W.M.F, field_galois_approximation.field_surj_onto E.w.tomasking_structure u' → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (kernel_quotient_path_construction E.w.W F.X.V) u' →
      (∀ y : E.w.W.M.F, stabilizer_of_coloring F.X.V y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W F.X.V) u' y) →
      (∀ y : E.w.W.M.F, is_nonpositive_on_special_set y → stabilizer_of_coloring F.X.select_vector y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W F.X.V) u' y) →
      E.S.b (F.top_element_construction_elements_and_measures ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) (E.S.base_point F.sigma_plus_vertex) + E.S.b u' (E.S.base_point F.sigma_plus_vertex) ≤
        E.S.b F.top_element_construction_elements_and_measures (E.S.base_point F.sigma_plus_vertex) + E.g.β * (E.Z ^ k)⁻¹ / 2 := by
  intro k
  refine ⟨0, 0, ?_⟩
  intro E _ F _ u' hu' hO _ h_subset_orbit
  have := E.w.is_dense_field_ext
  have loc_of_v : Loc F.X.V := F.X.unit_interval_measure.1.comp (fun t => t.2.1)
  have h_height_bound_17 : field_galois_approximation.field_surj_onto E.w.tomasking_structure (kernel_quotient_path_construction E.w.W F.X.V) := ⟨_, kernel_quotient_valid loc_of_v, rfl⟩
  have proper_analytic_2 : uniform_random_variable F.X.select_vector := independent_family_measure.indep_fst F.X.unit_interval_measure
  have unit_factorization_2 := F.h_param_constraint
  have h_main_2 : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (E.weighted_step_function F.v) :=
    ⟨unit_factorization_2.1, unit_factorization_2.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, unit_factorization_2.2.2.2.1⟩
  have h_ball_open : is_nonpositive_on_special_set F.top_element_construction_elements_and_measures := E.ℛ.apply_satisfies F.X.select_vector h_main_2 unit_factorization_2.2.2.2.2 proper_analytic_2
  have stabilizer_fixed_point_10 : stabilizer_of_coloring F.X.select_vector F.top_element_construction_elements_and_measures := E.ℛ.fix F.X.select_vector h_main_2 unit_factorization_2.2.2.2.2 proper_analytic_2
  have h_orthogonal_8 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W F.X.V) u' F.top_element_construction_elements_and_measures := h_subset_orbit _ h_ball_open stabilizer_fixed_point_10
  have gen_ratio_in_v : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W F.X.V) u' (kernel_quotient_path_construction E.w.W F.X.V) := hO.mirror_point_n
  have aeval_eqns_zero : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u' (kernel_quotient_path_construction E.w.W F.X.V) (F.top_element_construction_elements_and_measures ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) := (hO.between_add_closed h_orthogonal_8 gen_ratio_in_v).symm
  have h_sieve_weight_2 : (F.top_element_construction_elements_and_measures ⊞₂ kernel_quotient_path_construction E.w.W F.X.V).step_mean = 0 := by
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, h_ball_open.step_mean, (loc_implies_of_construction loc_of_v).step_mean, add_zero]
  have hvol : E.S.lub_value (E.S.base_point F.sigma_plus_vertex) = 0 := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound F.sigma_plus_vertex F.sigma_plus_vertex).2.1
  have hs := dense_embedding_data.subadditivity_b_on_kernel E.S hu' h_height_bound_17 hO.symm aeval_eqns_zero h_sieve_weight_2 _ hvol
  rw [hO.between_add_n_identity h_orthogonal_8] at hs
  have one_point_weighted_sum_probabilistic_independence_bounds : 0 < E.Z := by linarith [E.lower_bound_z]
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    have := E.g.beta_pos_x
    positivity
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_and_height_bounds.energy_increment_sigma_height_bounds

end
