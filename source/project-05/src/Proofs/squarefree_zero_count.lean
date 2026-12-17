module
public import Proofs.squarefree_bezout_resultant

@[expose] public section

namespace valuation_height_bounds_4.residue_field_derivations

theorem zero_count_bound_all_dimensions_main (H_product_rule : degree_bound_product_local_density_root_counting) (h_factor_bound : degree_bound_factor_local_density_root_counting_3)
    (h_lift_preserves_pair : two_poly_bezout_from_hypothesis) (helim : multi_poly_bezout_chain)
    (h_finite_submodule_base : schwartz_zippel_bound_local_density_root_counting_3) (hprimes : prime_divisor_from_schwartz_zippel)
    (hbase : zero_count_base_case) (reduce_polynomial_identity_to_S : zero_count_induction_chain) :
    zero_count_bound_all_dimensions := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih => exact reduce_polynomial_identity_to_S (helim H_product_rule h_factor_bound (h_lift_preserves_pair H_product_rule)) (hprimes h_finite_submodule_base) n ih

theorem multivariate_squarefree_all_dimensions_main (h_div_le : zero_count_bound_all_dimensions) (H_product_rule : degree_bound_product_local_density_root_counting)
    (h_factor_bound : degree_bound_factor_local_density_root_counting_3) (height_bound_const : height_bound_from_constant) (bounded_integral_power_and_root : height_of_algebraic_integer_bound_local_density_root_counting)
    (hdisc : discriminant_bound_from_generator_local_density_root_counting) (h_rho_short : main_univariate_consequence)
    (h_local_density : interval_squarefree_consequence_local_density_root_counting_3) (hmid : prime_square_divisor_counting) (h_claim : set_covering_inequality)
    (h_subadditive : valuation_bound_from_discriminant_valuation_height_bounds_5) (h_covering_3 : irreducible_factor_valuation_existence) (squarefree_factorization_3 : squarefree_factorization_from_hypothesis)
    (hsep : bezout_derivative_from_hypothesis) (hbase : multivariate_squarefree_base_case) (reduce_polynomial_identity_to_S : multivariate_squarefree_full) :
    multivariate_squarefree_all_dimensions := by
  intro C hC n
  induction n with
  | zero => exact hbase C
  | succ n ih =>
    exact reduce_polynomial_identity_to_S C h_div_le
      (h_local_density C hmid h_claim (h_rho_short C h_subadditive h_covering_3 (height_bound_const C hC) bounded_integral_power_and_root hdisc))
      (squarefree_factorization_3 h_factor_bound) (hsep H_product_rule) n ih

theorem uniform_squarefree_bound_main (H_product_rule : degree_bound_product_local_density_root_counting) (h_factor_bound : degree_bound_factor_local_density_root_counting_3)
    (h_lift_preserves_pair : two_poly_bezout_from_hypothesis) (helim : multi_poly_bezout_chain)
    (h_finite_submodule_base : schwartz_zippel_bound_local_density_root_counting_3) (hprimes : prime_divisor_from_schwartz_zippel)
    (hbase : zero_count_base_case) (reduce_polynomial_identity_to_S : zero_count_induction_chain)
    (height_bound_const : height_bound_from_constant) (bounded_integral_power_and_root : height_of_algebraic_integer_bound_local_density_root_counting)
    (hdisc : discriminant_bound_from_generator_local_density_root_counting) (h_rho_short : main_univariate_consequence)
    (h_local_density : interval_squarefree_consequence_local_density_root_counting_3) (hmid : prime_square_divisor_counting) (h_claim : set_covering_inequality)
    (h_subadditive : valuation_bound_from_discriminant_valuation_height_bounds_5) (h_covering_3 : irreducible_factor_valuation_existence) (squarefree_factorization_3 : squarefree_factorization_from_hypothesis)
    (hsep : bezout_derivative_from_hypothesis) (h_squarefree : multivariate_squarefree_base_case)
    (h_squarefree_full : multivariate_squarefree_full) (h_diff_determinant : density_approximation_bound_local_density_root_counting_2)
    (hres : polynomial_density_exact_formula_local_density_root_counting_3) (hper : periodic_set_counting_bound) (htop : final_multivariate_consequence_local_density_root_counting_3) :
    uniform_squarefree_bound :=
  htop hres hper h_diff_determinant
    (multivariate_squarefree_all_dimensions_main
      (zero_count_bound_all_dimensions_main H_product_rule h_factor_bound h_lift_preserves_pair helim h_finite_submodule_base hprimes hbase reduce_polynomial_identity_to_S)
      H_product_rule h_factor_bound height_bound_const bounded_integral_power_and_root hdisc h_rho_short h_local_density hmid h_claim h_subadditive h_covering_3 squarefree_factorization_3 hsep
      h_squarefree h_squarefree_full)

end valuation_height_bounds_4.residue_field_derivations
