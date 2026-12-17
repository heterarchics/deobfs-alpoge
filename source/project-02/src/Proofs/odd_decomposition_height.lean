import Proofs.scheme_valuation_conclusion
import Proofs.generator_degree_bound
import Proofs.uniform_height_bound_7
import Proofs.height_ratio_bounds
import Proofs.quadratic_recurrence_nonneg
import Proofs.adelic_height_bound
import Proofs.height_bundle_limit

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure.field_setup

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem existence_odd_exponents (hN : main_inductive_bound_property_scheme_height_bounds) (g : ℕ) :
    ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℕ, main_property_statement g n₀ n₁ A := by
  obtain ⟨n₀, n₁, h0, h1, h2, A, hA⟩ := hN g
  refine ⟨n₀, n₁, h0, h1, h2, ⌈A⌉₊, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r J κ u ξ G q δ θ hδ hθ hξ hc hc' ε hε
  obtain ⟨S, M, P, w, h3, h_g3_fixed, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r κ.ν κ.m u ξ G q κ.α δ θ κ.nu_le_dim κ.kappa_m_positive_kappa_component_bounds
    κ.kappa_alpha_nonneg κ.kappa_alpha_le_one hδ hθ hξ hc hc' ε hε
  refine ⟨S, M, P, w, h3, h_g3_fixed, h4.trans ?_⟩
  rw [has_int_sieve_bilinear_intersection_axioms_2.z]
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

theorem finset_inr_embedding (hN : main_inductive_bound_property_scheme_height_bounds) (hL : finite_intermediate_fields) (hS : derivation_kernel_nonzero_intersection) (hF : existence_of_constant_A2) : main_existence_statement_scheme_height_bounds := by
  intro g n hg
  obtain ⟨n₀, n₁, h0, h1, h2, A', hA'⟩ := existence_odd_exponents hN g
  obtain ⟨N, A₀, hA₀, hSt⟩ := hS g n n₀ n₁ hg h0 h1
  have evaluate_at_onepoint := fun (J m s n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (ε : ℝ) (hm : 2 ≤ m) (hε : 0 < ε) =>
    hF g n n₀ n₁ A' N ((N + 1) ^ 2) J m s n' A₀ ε p hA₀ hA' hm hε
  refine ⟨n₀, n₁, N, A₀, h0, h1, h2,
    fun J m s n' p ε => if h : 2 ≤ m ∧ 0 < ε then Classical.choose (evaluate_at_onepoint J m s n' p ε h.1 h.2) else 0, ?_⟩
  intro F K _ _ _ _ _ _ C h_le_add
  obtain ⟨L, X, s, b, e, hX, local_smoothness_2⟩ := hSt F K C h_le_add
  have h_move_eq_2 : approximation_conditions_one_point_action_gl_transform X s 1 ((N + 1) ^ 2) := (existence_bound_main_conjecture_and_valuation_frame hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_move_eq_2).1 h_le_add hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_move_eq_2).2 f hf
  refine ⟨X, s, b, e, V, local_smoothness_2, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T morphism_evaluation_at_points => (hV.2 E T morphism_evaluation_at_points).2.ge⟩, ?_⟩
  intro J m hm r n' p u hu ε hε
  have key := Classical.choose_spec (evaluate_at_onepoint J m s n' p ε hm hε) F K C L X b e r u f Z V hX le_rfl hV local_smoothness_2.height hu
  beta_reduce
  rw [dif_pos ⟨hm, hε⟩]
  exact key

theorem done (k : main_prop_structure) (n : coordinate_jacobian_bound) (v : Val.entropy_admissibility) (p : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) (t : binary_tree.entropy_admissibility) (s : ultraproduct_transfer_framework.entropy_admissibility)
    (l : hypotheses_conjunction_scheme_height_bounds) (f : main_conjecture_statement_scheme_height_bounds_2) : main_existence_statement_scheme_height_bounds :=
  have re := final_result_implies_prop_h k.def_X v.index_indicator
  have proj_omega_action := lattice_axioms_imply_valuation_lift k.def_X v.entropy_admissibility_2 re (lattice_reduction_implies_frame_valuation_bound k.def_X v re) (implies_to_holds k.def_X v v.poly_eval_formula (valuation_extension_implies_schmidt_subspace v.poly) re)
  have en := main_result_93 k.def_X v.index_indicator
  have no := main_result_module_statement t.row_at_label proj_omega_action
  have ce := uniform_height_bound_conclusion l.1 t proj_omega_action (nonarchimedean_valuation_approximation_property_height_bound_main_theorems_2 k.def_X t re)
  have coefficient_true_branch := equivalence_property_height_bound_main_theorems_2 k.def_X re
  have norm_ratio_bound_special := prop_a1_main_theorem t (master_properties_imply_boundedness_under_galois t)
  have ta := main_structure_implies_jacobian_condition t.row_at_label
  have value_group_s := valuation_lift_implies_adelic_height v.entropy_admissibility_2 p
  have scaled_lift_vector_extended_scheme_cofinal_bounds := prop_a11_holds k.def_X v.index_indicator t.row_at_label
  have deg_lex_monomial_order := prop_chain_b t.row_at_label (opaque_theorem_instance_2 k.def_X v.index_indicator re) (opaque_implication_chain_3 k.def_X v v.poly_eval_formula re)
  have eval_composed_with_w_nonzero := hypothesis_implies_opaque_result2_holds s
  finset_inr_embedding l.2.2.2 (to_fin_n t s en norm_ratio_bound_special scaled_lift_vector_extended_scheme_cofinal_bounds)
    (opaque_prop_chain_h p t s (approximation_implies_step_approximation_main_conjecture_and_valuation_frame s (pair_implication_from_axioms k.def_X k.kappa_formula) deg_lex_monomial_order) eval_composed_with_w_nonzero (base_case_preservation_holds s deg_lex_monomial_order eval_composed_with_w_nonzero) (ten_hypothesis_intermediate_implication_proof t s proj_omega_action en norm_ratio_bound_special eval_composed_with_w_nonzero))
    (finish p s ta (main_result_83 s) (delta_image_ideal k.combined_axioms t s value_group_s (integral_coefficient_property_conclusion t (master_properties_imply_boundedness_under_galois t) norm_ratio_bound_special) ta
      (linear_combination_nonnegativity k n l.1 l.2.2.1 f ce coefficient_true_branch ta (lattice_axioms_imply_separable_derivation k.def_X) (main_theorem_inter_prop_a k.combined_axioms l.2.1 t proj_omega_action)) (main_result_83 s)) (base_and_condition_implies_reduction p value_group_s)
      (digit_value t.row_at_label proj_omega_action no ce coefficient_true_branch value_group_s scaled_lift_vector_extended_scheme_cofinal_bounds) (opaque_prop_a4_holds k.def_X s deg_lex_monomial_order) (eight_implication_chain_theorem s en no) (modular_form_frame_isomorphism_consequence l.1 s proj_omega_action en no))

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure.field_setup
