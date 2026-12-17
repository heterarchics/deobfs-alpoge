import Proofs.det_congruence_pmod
import Proofs.witt_vector_rep_conditions

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

theorem existence_of_xi_at_level_witt_vector_fundamentals (data : existence_implication_prop) (h_intro_move : p_adic_reconstruction_prop) (move : group_action_laws) (base : det_eq_specialization)
    (congr : witt_vector_coeff) (r_equivariance_under_sl2z : det_scalar_compatibility) (names : unipotent_linear_equiv) (pull : det_matrix_product_rule) (step_bound_transfer : finsupp_support_smul)
    (smul_approx_ghost : verschiebung_condition) (exists_independent_single_family : scaling_embedding_opaque) (shear_map : row_operation_invariance) (second : dft_shift_operator) (h_one_meet_low : hyp_one_meet_low)
    (fin_prod_embedding : character_sum_invariance) : existence_of_xi_at_level_algebraic_number_theory_minkowski := by
  intro _ multi_poly_index_map lines p _ _ W _ D S U lam m hU hI ok
  have h_exists_14 : line_action_compatibility_prop := move multi_poly_index_map
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨build_multilinear_map_from_structure R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base h_intro_move p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a morphism_evaluation_at_points h_intro_13 hw
    exact pull h_intro_move h_exists_14 names p W D S U lam m hU hI ok R Z L w a morphism_evaluation_at_points h_intro_13 hw
  · intro A σ _ _ _ Z w a g morphism_evaluation_at_points hw
    exact r_equivariance_under_sl2z h_intro_move h_exists_14 p W D S U lam m hU hI ok R Z w a g morphism_evaluation_at_points hw
  · intro A σ _ _ _ Z w w' a morphism_evaluation_at_points hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a morphism_evaluation_at_points hw hc
  · intro A _ _ Z l morphism_evaluation_at_points
    have e0 : (1 : transfer_structure_congruence p m).1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 := rfl
    have e1 : map_scalar_mult (1 : transfer_structure_congruence p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, loc_rename (module_action_property m Z) (teichmuller_rep_eval (Function.Embedding.refl ℕ) ((1 : transfer_structure_congruence p m).1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)))) = Z k :=
      h_intro_move p m Z morphism_evaluation_at_points
    exact ⟨_, step_bound_transfer p W D S U lam m hU hI ok R Z _ 1 l morphism_evaluation_at_points e0 e1 spec,
      smul_approx_ghost h_intro_move h_exists_14 p W D S U lam m hU hI ok R Z _ 1 l morphism_evaluation_at_points e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' morphism_evaluation_at_points hZ'
    exact exists_independent_single_family h_intro_move h_exists_14 step_bound_transfer smul_approx_ghost h_one_meet_low fin_prod_embedding p W D S U lam m hU hI ok R Z Z' morphism_evaluation_at_points hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact shear_map p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second h_intro_move h_exists_14 step_bound_transfer smul_approx_ghost h_one_meet_low fin_prod_embedding p W D S U lam m hU hI ok R ι i l c hc

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
