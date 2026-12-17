module

public import Proofs.valuation_join_bounds
public import Proofs.decomposition_complexity_bound
public import Proofs.computation_contradiction
public import Proofs.frame_cover_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure natural_params_struct where
  (a e K n₀ cp : ℕ)
structure extended_params_struct where
  (e' x C C₂ C₃ n₀ β K : ℕ)

structure automorphic_data_axioms where
  (T' l H π b q cubic_rational_function_identity triangular_group_structure semiconj_map k₀ W₀ T₂ l₂ y : ℕ)
  (I₁ Co theta_span_condition_cyclotomic_field_height_bounds no γ₁ p_adic_field_data_2 σ₁ q₁ I₂ coeffs_in_valuation_ring eq_pow_two_3 upper_triangular_forces_zero_column γ₂ weight_eq σ₂ σ₃ : ℕ)
  (D₁ D s Δ h h₀ eq_pow_two_4 eq_pow_two_2 eq_pow_two_6 eq_pow_two_5 Λ analytic_continuation_data x₂ d ceil_t_pow W₃ : ℕ)
  (v₀ v lam z kt C₀ C₀' n witt_index_inr_inr_inr_inl c₁ c c₂ g m₁ m₃ sign_form w eta_to_fourth : ℕ)
  D_positive : 0 < D

namespace automorphic_data_axioms
variable (k : natural_params_struct) (pair_four_eq_neg_2 : extended_params_struct) (P : automorphic_data_axioms)
abbrev T := P.T' + (P.l + 1)
abbrev W_x_T_l := Fin P.W₀ × bool_vec (P.T₂ + P.l₂)
abbrev instance_problem_instance_parameters_2 := is_good_map (k.a * P.I₁ + 1) (k.a * P.I₁ + 1) P.γ₁ P.p_adic_field_data_2 (P.l + 1) (0 + k.a + 1)
abbrev instance_problem_instance_parameters_3 := sigma_pair_index_type (k.a * P.I₁ + 1) (k.a * P.I₁ + 1)
abbrev combined_type_problem_instance_parameters_2 := P.instance_problem_instance_parameters_2 k ⊕ P.instance_problem_instance_parameters_3 k × bool_vec (P.l + 1)
abbrev α := 0 + k.K * P.no
abbrev combined_type_problem_instance_parameters_3 := is_good_map (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) P.γ₂ P.weight_eq P.l₂ (P.α k + k.a + 1) ⊕
  sigma_pair_index_type (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) × bool_vec P.l₂
abbrev bundle (ε : bool_vec P.T' × bool_vec (P.l + 1) ≃+ bool_vec P.T)
    (ψ : (bool_vec P.T × Fin (P.H + 1) × Fin P.π → Fin P.b → F) → bool_vec P.T × Fin (P.H + 1) × Fin P.π →
      bool_vec P.T × (Fin (P.H + 1) × Fin P.π ⊕ Fin P.cubic_rational_function_identity))
    (cn : Fin (P.H + 1) × Fin P.π ⊕ Fin P.triangular_group_structure × Bool ⊕ Fin P.semiconj_map ↪ bool_vec P.T) : complex_structure_circuit_complexity_encoding :=
  ⟨P.T', P.l, P.T, P.H, P.π, P.b, P.cubic_rational_function_identity, P.triangular_group_structure, P.semiconj_map, P.k₀, ε, P.W_x_T_l, P.instance_problem_instance_parameters_2 k, P.instance_problem_instance_parameters_3 k, ψ, cn⟩
def i₁ := 1 + k.e * P.I₁
def k₁ := k.e * P.I₂ + 1
def total_index_bound := P.i₁ k + (P.H + 1) * P.k₁ k
def period_domain_seminorm_axiom_bundle : Frame := ⟨fun j => if j = 0 then P.h else if j < P.i₁ k then P.eq_pow_two_4 else if j < P.total_index_bound k then P.eq_pow_two_2 else P.h,
  P.D, P.s, P.Δ, P.D_positive⟩
def n₁ := (0 + 3) ^ 2 * P.y * 2 ^ P.T'
def y₂ := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ * (k.K * 2 ^ (P.l + 1) * theta_log_map (2 ^ (P.l + 1)) * P.q₁ ^ 50)
def y_two_alt := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ *
  ((0 + k.a + 1) * 2 ^ (P.l + 1) + 2 * (k.K * 2 ^ (P.l + 1) * theta_log_map (2 ^ (P.l + 1))))
def n₂ := (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ P.T₂
def scaled_n2_term := 2 ^ (k.a * P.I₂) * P.n₂ k
def complex_bound_term := (k.a * P.I₂ + 2) * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ *
  ((P.α k + k.a + 1) * 2 ^ P.l₂ + 2 * (k.K * 2 ^ P.l₂ * theta_log_map (2 ^ P.l₂)))
def q₂ := 10 ^ 5 + 4 * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ + P.weight_eq + (P.α k + k.a + 1) * (P.l₂ + (k.a * P.I₂ + 1))
def idx_2 (b : Bool) := cond b P.eq_pow_two_5 P.eq_pow_two_6
def scaled_card_term := 2 ^ (P.T₂ + P.l₂) * card (P.combined_type_problem_instance_parameters_2 k)
def weight_function_sieve_bilinear_intersection_axioms (b : Bool) := 2 * P.idx_2 b * 2 ^ (k.a * P.I₂ + 1) * (P.q₂ k + 3 * P.Λ) ^ 1020 + P.scaled_n2_term k +
  10 ^ 6 * (P.idx_2 b * card (P.combined_type_problem_instance_parameters_3 k) + P.scaled_card_term k + 1) * (P.Λ + P.l₂ + 1) ^ 3
def linear_combination_problem_instance_parameters := P.W₀ * P.eq_pow_two_6 + P.analytic_continuation_data * P.eq_pow_two_5
def e2_matrix_product := card P.W_x_T_l * card (P.instance_problem_instance_parameters_3 k) * 2 ^ (P.l + 1)
def p₁ : box_parameter := ⟨0, 0, P.e2_matrix_product k, 0, P.e2_matrix_product k⟩
def p₂ : box_parameter := ⟨k.e * P.I₂, 0, 10 ^ 6 * (P.W₀ * (P.weight_function_sieve_bilinear_intersection_axioms k false + P.eq_pow_two_6 * card (P.combined_type_problem_instance_parameters_3 k) + P.scaled_n2_term k + (k.e * P.I₂ + 1) * P.T) +
    P.analytic_continuation_data * (P.weight_function_sieve_bilinear_intersection_axioms k true + P.eq_pow_two_5 * card (P.combined_type_problem_instance_parameters_3 k) + P.scaled_n2_term k + P.scaled_card_term k) + (k.e * P.I₂ + 1) * P.T ^ 2) + 2 * P.x₂ * P.T ^ 4,
  P.x₂ * P.T ^ 2, P.W₀ * (P.scaled_n2_term k + P.eq_pow_two_6 * card (P.combined_type_problem_instance_parameters_3 k) + 3 * P.T) +
    P.analytic_continuation_data * (P.scaled_n2_term k + P.scaled_card_term k + P.eq_pow_two_5 * card (P.combined_type_problem_instance_parameters_3 k) + 3 * P.T)⟩
def p₃ : box_parameter := ⟨1, P.linear_combination_problem_instance_parameters * P.ceil_t_pow, 10 * (P.linear_combination_problem_instance_parameters * P.ceil_t_pow + 1), 0, P.linear_combination_problem_instance_parameters * P.ceil_t_pow + 1⟩
def pre : box_parameter := P.p₁ k + (P.p₂ k + P.p₃)
def OpSubgroupStructure := Nat.log 2 P.T + 1
def weighted_assignment_eval (u : ℕ) : box_parameter := bound_tuple_constructor pair_four_eq_neg_2.C₂ pair_four_eq_neg_2.K P.OpSubgroupStructure P.v u + ⟨0, 0, 0, P.v / u * (P.T + P.T + P.T) ^ 11, 0⟩
def sum_problem_instance_parameters := P.scaled_n2_term k + P.scaled_card_term k
def tuple_x : box_parameter := ⟨P.lam, P.z ^ 2 * P.lam * pair_four_eq_neg_2.K * P.v, P.z ^ 2 * P.lam * pair_four_eq_neg_2.K * P.v * (P.kt + 1) ^ 2, 0,
  P.z ^ 2 * P.lam * P.v⟩
def pair_set_bounded_dependence_structure : box_parameter := P.weighted_assignment_eval pair_four_eq_neg_2 (2 ^ (P.l + 1)) + (P.weighted_assignment_eval pair_four_eq_neg_2 (P.sum_problem_instance_parameters k) + P.tuple_x pair_four_eq_neg_2)
def p : box_parameter := P.pair_set_bounded_dependence_structure k pair_four_eq_neg_2 + ⟨0, (P.pre k).S + (P.pre k).cm, (P.pre k).s + (P.pre k).S, (P.pre k).α, 0⟩
def r := P.total_index_bound k + 1 + (P.H + 1) * (P.p k pair_four_eq_neg_2).term_soudpy
abbrev define_val_composition (φ : (Fin (8 * P.n + 8) → F) → SignType × ℤ) : Val :=
  (Val.mk_interval (P.total_index_bound k + 1) ((P.H + 1) * (P.p k pair_four_eq_neg_2).term_soudpy) φ).height_sum_le_bounded_arithmetic_instances_3 (Val.mk_interval 0 (P.total_index_bound k + 1) (sign_type_with_integer P.d))
end automorphic_data_axioms

structure valid_params_probabilistic_independence_bounds (k : natural_params_struct) (pair_four_eq_neg_2 : extended_params_struct) (P : automorphic_data_axioms) : Prop where
  one_le_I_one : 1 ≤ P.I₁
  one_le_two_pow_nat : 0 + 3 ≤ 2 ^ P.I₁
  positive_definite_preserved_by : 1 ≤ P.Co
  k_times_Co_le : k.K * P.Co ≤ P.theta_span_condition_cyclotomic_field_height_bounds
  n0_mul_pow_three_le_no : k.n₀ * (P.Co + P.theta_span_condition_cyclotomic_field_height_bounds) ^ 3 ≤ P.no
  no_divides_two_pow_l_plus_one : P.no ∣ 2 ^ (P.l + 1)
  K_mul_no_le_two_pow : k.K * P.no ≤ 2 ^ (P.l + 1)
  K_Co_no_mul_le_D_one : k.K * (P.Co + P.theta_span_condition_cyclotomic_field_height_bounds) * P.no ≤ P.D₁
  one_le_gamma_one : 1 ≤ P.γ₁
  gamma_one_le_two_pow_I_one : P.γ₁ ≤ 2 ^ P.I₁
  six561_plus_k_a_I_one_lt_two_pow : 6561 + k.a * P.I₁ < 2 ^ P.p_adic_field_data_2
  two_pow_k_a_I_one_mul_gamma_one_le_two_pow_l_plus_one : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1)
  six561_plus_k_a_I_one_plus_le_q_one : 6561 + k.a * P.I₁ + P.p_adic_field_data_2 ≤ P.q₁
  k_a_plus_1000_le_q_one : 0 + k.a + 1000 ≤ P.q₁
  l_plus_one_le_q_one : P.l + 1 ≤ P.q₁
  two_pow_l_plus_one_mul_expression_le_y : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.semiconj_map) ≤ P.y
  nine_mul_y_mul_two_pow_k_a_I_one_le_two_pow_T_prime : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T'
  two_pow_k_a_I_one_mul_sigma_one_le_n_one : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁
  c_one_plus_product_term_plus_s_le : P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * theta_log_map (2 ^ (P.l + 1))) + 3) + P.s ≤ P.eq_pow_two_4
  opaque_predicate_on_partition_parameters : (make_partition_params k.K P.Co P.theta_span_condition_cyclotomic_field_height_bounds (P.l + 1)).parameter_constraints_modular_lift_approximations P.eq_pow_two_4 (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁
  two_mul_sum_le_two_pow_T_times_card_times_product : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.semiconj_map) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.W_x_T_l) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁)
  one_le_y_x : 1 ≤ P.y
  zero_pos_def : 0 < P.D₁
  D1 : P.D₁ ≤ P.D
  hH : P.h ≤ P.eq_pow_two_4
  HH : P.eq_pow_two_4 ≤ P.eq_pow_two_2
  l1 : 0 < P.q
  choice_q_H_pi_bound : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π
  m_divisible_by_three : (P.H + 1) * P.π + P.triangular_group_structure * 2 + P.semiconj_map ≤ 2 ^ P.T
  choice_cp_log_q_bound : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.cubic_rational_function_identity
  le_H_plus_one_times_pi : P.cubic_rational_function_identity ≤ (P.H + 1) * P.π
  choice_H_plus_one_le_2_b : P.H + 1 ≤ 2 ^ P.b
  choice_b_le_T : P.b ≤ P.T
  spec_condition_a : 10 ^ 8 ≤ P.T
  bound_iterated : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T
  k_leq_R_bound : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.triangular_group_structure * 2 ^ P.T)
  card_le_two_pow_T : card (P.instance_problem_instance_parameters_3 k) ≤ 2 ^ P.T
  block_matrix_assembly : (P.k₀ + k.e * P.I₁ + P.triangular_group_structure + P.semiconj_map + (P.H + 1) * (P.π + card P.W_x_T_l *
      (2 ^ (k.a * P.I₁ + 1) + card (P.instance_problem_instance_parameters_2 k) + card (P.instance_problem_instance_parameters_3 k)) + 1)) * (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.p_adic_field_data_2 +
      (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.witt_index_inr_inr_inr_inl
  le_two_pow_T : P.witt_index_inr_inr_inr_inl ≤ 2 ^ P.T
  i_two_ge_one : 1 ≤ P.I₂
  inv_gamma_mul_eq_one : P.α k + 3 ≤ 2 ^ P.I₂
  iterate_three_eq_compose : 1 ≤ P.coeffs_in_valuation_ring
  iterate_four_eq_compose : k.K * P.coeffs_in_valuation_ring ≤ P.eq_pow_two_3
  choice_cubic_bound : k.n₀ * (P.coeffs_in_valuation_ring + P.eq_pow_two_3) ^ 3 ≤ P.upper_triangular_forces_zero_column
  iterate_six_unfold : P.upper_triangular_forces_zero_column ∣ 2 ^ P.l₂
  k_times_bounded_by_power_of_two : k.K * P.upper_triangular_forces_zero_column ≤ 2 ^ P.l₂
  choice_triple_product_bound_choice_cardinality_bounds_3 : k.K * (P.coeffs_in_valuation_ring + P.eq_pow_two_3) * P.upper_triangular_forces_zero_column ≤ P.D₁
  gamma_two_lower_bound_one : 1 ≤ P.γ₂
  gamma2_upper_bound_by_two_pow_I2 : P.γ₂ ≤ 2 ^ P.I₂
  choice_complex_inequality : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.weight_eq
  y2_lower_bound_by_one : 1 ≤ P.y₂ k
  card_combined_type_le_y2 : card (P.combined_type_problem_instance_parameters_2 k) ≤ P.y₂ k
  choice_y2_power_bound : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂
  choice_sigma3_bound : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k
  choice_combined_upper_bound : P.c₂ + P.W₀ * 2 ^ P.T * P.scaled_n2_term k * (4 * (k.K * 2 ^ P.l₂ * theta_log_map (2 ^ P.l₂)) + 3) + P.s ≤ P.eq_pow_two_2
  choice_structural_property : (make_partition_params k.K P.coeffs_in_valuation_ring P.eq_pow_two_3 P.l₂).parameter_constraints_modular_lift_approximations P.eq_pow_two_2 (P.W₀ * 2 ^ P.T * P.scaled_n2_term k) P.σ₂
  choice_final_inequality : 2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.combined_type_problem_instance_parameters_2 k) * 2 ^ P.T₂)) ≤ P.eq_pow_two_6 * (2 ^ (k.a * P.I₂ + 1) * P.γ₂)
  bound_on_scaled_n2 : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.eq_pow_two_5 * 2 ^ (k.a * P.I₂ + 1)
  bound_sum_below_lambda : ∀ b, 2 * (P.idx_2 b * (2 ^ (k.a * P.I₂ + 1) + card (P.combined_type_problem_instance_parameters_3 k)) + P.scaled_card_term k + 1) ≤ 2 ^ P.Λ
  scaled_n2_term_below_lambda : P.scaled_n2_term k < 2 ^ P.Λ
  q2_le_lambda_exponential_bound : P.q₂ k ≤ 2 ^ P.Λ
  sigma2_sigma3_bound : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.analytic_continuation_data * 2 ^ P.T)
  polynomial_T_bound_x2 : (P.W₀ + P.analytic_continuation_data + 1) * P.T ^ 5 ≤ P.x₂
  x2_le_T_exponential_bound : P.x₂ ≤ 2 ^ P.T
  W0_le_T : P.W₀ * P.scaled_n2_term k ≤ 2 ^ P.T
  c_le_c2 : P.c + P.e2_matrix_product k * 2 ^ P.T ≤ P.c₂
  d1 : P.D₁ * P.complex_bound_term k + P.complex_bound_term k < 2 ^ P.d
  d2 : 2 ^ P.d ≤ P.D
  d3 : card (P.combined_type_problem_instance_parameters_3 k) + (P.total_index_bound k + 1) * (P.d + 1) + 3 ≤ P.ceil_t_pow
  D4_vec_mul_injective : 2 * P.linear_combination_problem_instance_parameters ≤ P.W₃ * 2 ^ (2 * P.ceil_t_pow)
  complex_sum_bounded_by : P.c + (P.e2_matrix_product k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.linear_combination_problem_instance_parameters * P.ceil_t_pow + 1) * 2 ^ P.T + P.s ≤ P.eq_pow_two_2
  x1 : 1 ≤ P.C₀
  c0_prime_bound : 32 * (pair_four_eq_neg_2.x + 1 + 1) * (P.C₀ + pair_four_eq_neg_2.β) ≤ P.C₀'
  n0_times_c0_cubed_bound : pair_four_eq_neg_2.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n
  delta_le_v0_times_two_pow_T : P.Δ ≤ P.v₀ * 2 ^ P.T
  n_is_positive_choice_cardinality_bounds : 0 < P.n
  n_le_T_choice_cardinality_bounds_3 : P.n ≤ P.T
  bound_256C_h_le_C0_v0_2T : 256 * pair_four_eq_neg_2.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T
  bound_512C_sq_le_C0 : 512 * pair_four_eq_neg_2.C ^ 2 ≤ P.C₀
  bound_256C_sq_x_beta_le_C0prime : 256 * pair_four_eq_neg_2.C ^ 2 * (pair_four_eq_neg_2.x + 2) * (P.C₀ + pair_four_eq_neg_2.β) ≤ P.C₀'
  bound_C0_C0prime_beta_times_n_le_D : (P.C₀ + P.C₀' + pair_four_eq_neg_2.β) * P.n ≤ P.D
  bound_3T_pow_C2_le_2_l1 : (P.T + P.T + P.T) ^ pair_four_eq_neg_2.C₂ ≤ 2 ^ (P.l + 1)
  bound_card_terms_times_2_l1_le_v : (card P.W_x_T_l * card (P.instance_problem_instance_parameters_3 k) + (P.π + (P.cubic_rational_function_identity + (P.triangular_group_structure * 2 + P.semiconj_map)))) * 2 ^ (P.l + 1) ≤ P.v
  bound_2_3T4_C2_times_2_l1_le_v : 2 ^ (3 * P.T / 4 + pair_four_eq_neg_2.C₂) * 2 ^ (P.l + 1) ≤ P.v
  bound_C2_v0_le_v : pair_four_eq_neg_2.C₂ * P.v₀ ≤ P.v
  bound_C2_v_le_2_T : pair_four_eq_neg_2.C₂ * P.v ≤ 2 ^ P.T
  triple_T_pow_C2_le_sum_term : (P.T + P.T + P.T) ^ pair_four_eq_neg_2.C₂ ≤ P.sum_problem_instance_parameters k
  bound_W0_times_le_v : (P.W₀ + P.analytic_continuation_data) * P.sum_problem_instance_parameters k ≤ P.v
  bound_2_3T4_C2_times_le_v : 2 ^ (3 * P.T / 4 + pair_four_eq_neg_2.C₂) * P.sum_problem_instance_parameters k ≤ P.v
  ceil_t_pow_le_T : P.ceil_t_pow ≤ P.T
  sq_ceil_t_pow_le_z_pow_e_prime : P.ceil_t_pow ^ 2 ≤ P.z ^ pair_four_eq_neg_2.e'
  C3_le_z_choice_cardinality_bounds_3 : pair_four_eq_neg_2.C₃ ≤ P.z
  log2T_plus2_pow_C3_le_lam_choice_cardinality_bounds_3 : (Nat.log 2 P.T + 2) ^ pair_four_eq_neg_2.C₃ ≤ P.lam
  C3_mul_n_plus_log2T_sq_le_kt : pair_four_eq_neg_2.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt
  W3_pow2w_le_v : P.W₃ * 2 ^ (2 * P.ceil_t_pow) * (P.ceil_t_pow + 1) ≤ P.v
  pow_T_half_mul_T_powC3_le_v : 2 ^ (P.T / 2 + 2 * P.ceil_t_pow + P.kt) * P.T ^ pair_four_eq_neg_2.C₃ ≤ P.v
  C3_mul_v0_le_v : pair_four_eq_neg_2.C₃ * P.v₀ ≤ P.v
  z2_lam_v_le_2T : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T
  two_le_ceil_t_pow : 2 ≤ P.ceil_t_pow
  fin : ∀ ε ψ cn φ, (∀ v, |(φ v).2| ≤ (P.D : ℤ)) → complex_parameter_structure (P.bundle k ε ψ cn) (P.define_val_composition k pair_four_eq_neg_2 φ) (P.period_domain_seminorm_axiom_bundle k) (P.p k pair_four_eq_neg_2) P.y (k.e * P.I₁)
    (P.k₁ k) (P.r k pair_four_eq_neg_2) P.h P.h₀ P.witt_index_inr_inr_inr_inl (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.y_two_alt k) P.g P.m₁ P.m₃
    P.sign_form P.w P.eta_to_fourth

end
end entropy_decomposition_determinant.circuit_complexity_encoding
