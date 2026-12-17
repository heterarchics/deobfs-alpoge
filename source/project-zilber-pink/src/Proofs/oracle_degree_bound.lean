module
public import Proofs.witt_vector_height_2
public import Proofs.witt_frobenius_endomorphism
public import Proofs.integral_element_height_bound

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

theorem main_oracle_degree_bound_conclusion (h1 : integral_basis_existence_bounded_height_framework) (h2 : norm_polynomial_representation) (h3 : coefficient_lift_bound_bounded_height_framework) (h4 : norm_witt_vector_decomposition) (h5 : main_congruence_condition_bounded_height_framework) (reduction_coordinate_height_dichotomy : witt_vector_conclusion) :
    oracle_property combined_degree_bound_bounded_height_framework := by
  classical
  refine ⟨lower_bound_by_square, ?_⟩
  intro d ι κ _ _ n s k J₀ Q hι hκ hd quadratic_form_real_part_nonnegativity hn hs hC
  intro F _ _ hF J z ρ u g τ γ M hJ₀ hbound_3 hz hρ hu hM neg_vec_bound_2
  obtain ⟨θ, f, Δ, co, hT⟩ := h1 F d hF
  obtain ⟨Nf, h_det_nonzero, h_n_ne_zero_2, hNe⟩ := h2 F d θ f Δ co hT
  have q_pos_2 : (0 : ℝ) < (((Q + 1) * combined_degree_bound_bounded_height_framework k : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos Q) (combined_degree_bound_positivity k))
  obtain ⟨ρ', h_rho_cond, h_teichmuller_mem, h_factorization_4⟩ := h3 F d k θ f Δ co hT ι κ ρ (J / (((Q + 1) * combined_degree_bound_bounded_height_framework k : ℕ) : ℝ))
    (fun i => (hρ i).1) (fun i a => (le_div_iff₀' q_pos_2).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, h_coeff_degree, hpk, h_homogeneous_in_set⟩ := h5 F d ι κ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M hT hι hκ hd quadratic_form_real_part_nonnegativity hn hs
    h_det_nonzero h_n_ne_zero_2 hNe h_rho_cond h_teichmuller_mem h_factorization_4 hC hJ₀ hbound_3 hz hρ hu hM neg_vec_bound_2
  have hΔ : ¬ (p : ℤ) ∣ Δ := fun h => h_coeff_degree (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := h4 F d θ f Δ co hT p hΔ
  refine ⟨p, hp, σ, fun h => h_coeff_degree (dvd_mul_of_dvd_left h Δ),
    lt_of_le_of_lt (le_trans (Nat.le_self_pow two_ne_zero k) (lower_bound_by_square k)) hpk, hσ, ?_⟩
  exact reduction_coordinate_height_dichotomy F d ι κ n s k θ f Δ co Nf ρ' z ρ u g τ γ p σ hT hd quadratic_form_real_part_nonnegativity hNe (fun i => (hρ i).1) h_factorization_4 hΔ hσ h_homogeneous_in_set

theorem multivariate_identity_with_integral_basis (t0 : chain_of_propositions_bounded_height_framework) (t1 : exists_integral_element_small_house_bounded_height_framework_2) (t2 : minimal_polynomial_coefficient_bound) (sum_bounded_by_next_growth : discriminant_and_integral_basis) (opaque_implication_3 : coordinate_valuation_bound)
    (n1 : norm_polynomial_representation) (r1 : coefficient_lift_bound_bounded_height_framework) (e0 : hensel_implies_target_bounded_height_framework_3) (e1 : hensel_lift_separable) (a1 : main_congruence_condition_bounded_height_framework)
    (x0 : main_theorem_implication_chain_bounded_height_framework) (x1 : monomial_norm_membership) (c0_prime_bound : evaluation_compatibility_bounded_height_framework) (n0_times_c0_cubed_bound : indeterminate_image_formula) (delta_le_v0_times_two_pow_T : null_ideal_monotonicity_bounded_height_framework_3) (n_is_positive_choice_cardinality_bounds : filtration_shift_bound) (n_le_T_choice_cardinality_bounds_3 : coefficientwise_ideal_inclusion)
    (bound_256C_h_le_C0_v0_2T : number_field_witt_coefficient_identity) (bound_512C_sq_le_C0 : norm_product_witt_identity) : oracle_property combined_degree_bound_bounded_height_framework :=
  main_oracle_degree_bound_conclusion (t0 t1 t2 sum_bounded_by_next_growth opaque_implication_3) n1 r1 (e0 e1) a1 (x0 x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T n_is_positive_choice_cardinality_bounds n_le_T_choice_cardinality_bounds_3 bound_256C_h_le_C0_v0_2T bound_512C_sq_le_C0)

end bounded_height_framework
