module

public import Proofs.det_congruence_specialization
public import Proofs.witt_vector_conditions
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open spectral_character_approximation.witt_vector_p_adic_framework entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

theorem existence_of_xi_at_level_witt_vector_fundamentals (data : existence_implication_prop) (h_intro_move : p_adic_reconstruction_prop) (move : group_action_laws) (base : det_eq_specialization)
    (congr : witt_vector_coeff) (r_equivariance_under_sl2z : det_scalar_compatibility) (names : unipotent_linear_equiv) (pull : det_matrix_product_rule) (transitive_via : finsupp_support_smul)
    (smul_approx_ghost : verschiebung_condition) (entropy_dual_neg : scaling_embedding_opaque) (rel_update : row_operation_invariance) (second : dft_shift_operator) (h_one_meet_low : hyp_one_meet_low)
    (rep_affine_floor : character_sum_invariance) : existence_of_xi_at_level_algebraic_number_theory_minkowski := by
  intro _ reindex_2 lines p _ _ W _ D S U lam m hU hI ok
  have h_exists_25 : line_action_compatibility_prop := move reindex_2
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨build_multilinear_map_from_structure R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base h_intro_move p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a one_point_weighted_sum_probabilistic_independence_bounds h_intro_11 hw
    exact pull h_intro_move h_exists_25 names p W D S U lam m hU hI ok R Z L w a one_point_weighted_sum_probabilistic_independence_bounds h_intro_11 hw
  · intro A σ _ _ _ Z w a g one_point_weighted_sum_probabilistic_independence_bounds hw
    exact r_equivariance_under_sl2z h_intro_move h_exists_25 p W D S U lam m hU hI ok R Z w a g one_point_weighted_sum_probabilistic_independence_bounds hw
  · intro A σ _ _ _ Z w w' a one_point_weighted_sum_probabilistic_independence_bounds hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a one_point_weighted_sum_probabilistic_independence_bounds hw hc
  · intro A _ _ Z l one_point_weighted_sum_probabilistic_independence_bounds
    have e0 : (1 : transfer_structure_congruence p m).1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 := rfl
    have e1 : cyclic_permutation (1 : transfer_structure_congruence p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, loc_action (equivariant_homomorphism_construction m Z) (teichmuller_rep_eval (Function.Embedding.refl ℕ) ((1 : transfer_structure_congruence p m).1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)))) = Z k :=
      h_intro_move p m Z one_point_weighted_sum_probabilistic_independence_bounds
    exact ⟨_, transitive_via p W D S U lam m hU hI ok R Z _ 1 l one_point_weighted_sum_probabilistic_independence_bounds e0 e1 spec,
      smul_approx_ghost h_intro_move h_exists_25 p W D S U lam m hU hI ok R Z _ 1 l one_point_weighted_sum_probabilistic_independence_bounds e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' one_point_weighted_sum_probabilistic_independence_bounds hZ'
    exact entropy_dual_neg h_intro_move h_exists_25 transitive_via smul_approx_ghost h_one_meet_low rep_affine_floor p W D S U lam m hU hI ok R Z Z' one_point_weighted_sum_probabilistic_independence_bounds hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact rel_update p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second h_intro_move h_exists_25 transitive_via smul_approx_ghost h_one_meet_low rep_affine_floor p W D S U lam m hU hI ok R ι i l c hc

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
