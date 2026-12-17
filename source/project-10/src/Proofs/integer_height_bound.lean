module
public import Proofs.diophantine_approximation_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
open bounded_height_framework.height_bound_implications.shift_invariance_bounds

theorem full_chain_implication_conditional (h_intro_43 : alternative_main_conditional) (h_null_membership : null_membership_proposition) (h_intro_var_22 : frobenius_coefficient_properties)
    (h_field_embedding : diophantine_approximation_existence_filtered_submodule_main_theorem) (intro_param_2 : eval_bound_degree_k) (h_intro_3 : matrix_construction_exists) : full_chain_implication_witt_vector_polynomial_idioms :=
  h_intro_43 h_null_membership h_intro_var_22 h_field_embedding intro_param_2 h_intro_3

theorem hypotheses_imply_height_bound (h_intro_43 : final_implication_filtered_submodule_main_theorem) (h_bounded_height : main_theorem_statement_filtered_submodule_main_theorem) (h_homogeneous_in_ideal : homogenization_properties) (quad_bound : rename_multiply_height_bound_filtered_submodule_main_theorem_2)
    (h_aeval_nonzero : rational_to_integer_clearing) (h_integ_implies_ub : cone_module_product_expansion) (h_param_6 : padic_val_log_identity) (intro_param_2 : eval_bound_degree_k) (h_ghost_ball_bounds : main_existence_statement_filtered_submodule_main_theorem) : hypotheses_imply_height_witt_vector_polynomial_idioms :=
  h_intro_43 h_bounded_height h_homogeneous_in_ideal quad_bound h_aeval_nonzero h_integ_implies_ub h_param_6 intro_param_2 h_ghost_ball_bounds

theorem integer_height_bound_iff_characterization : filtered_submodule_main_theorem ↔ ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ),
    0 < n → 0 < k → ∃ κ, ∀ m, ∃ J₀ Q : ℕ, polynomial_auxiliary_condition α β σ φ n k κ m J₀ Q := Iff.rfl

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
