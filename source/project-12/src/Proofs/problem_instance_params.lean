module

public import Proofs.valuation_bound_combinatorics
public import Proofs.circuit_complexity_encoding_4
public import Proofs.complexity_contradiction
public import Proofs.frame_inductive_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord normed_field_to_absolute_value_eq_norm inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure natural_params_struct where
  (a e K n₀ cp : ℕ)
structure extended_params_struct where
  (e' x C C₂ C₃ n₀ β K : ℕ)

structure large_params_struct where
  (T' l H π b q quadratic_fourier_condition option_eval_logheight semiconj_map k₀ W₀ T₂ l₂ y : ℕ)
  (I₁ Co theta_span_condition_cyclotomic_field_height_bounds no γ₁ p_adic_field_data σ₁ q₁ I₂ index_type_d eq_pow_two_3 upper_triangular_forces_zero_column γ₂ weight_eq σ₂ σ₃ : ℕ)
  (D₁ D s Δ h h₀ eq_pow_two_4 eq_pow_two_2 eq_pow_two_6 eq_pow_two_5 Λ weight_bracket_coefficients x₂ d ceil_t_pow W₃ : ℕ)
  (v₀ v lam z kt C₀ C₀' n witt_index_inr_inr_inr_inl c₁ c c₂ g m₁ m₃ tower_function_growth_tower_construction w eta_to_fourth : ℕ)
  D_positive : 0 < D

namespace large_params_struct
variable (k : natural_params_struct) (scaled_product_le_c_m_sq_c_le_one : extended_params_struct) (P : large_params_struct)
abbrev T := P.T' + (P.l + 1)
abbrev W_x_T_l := Fin P.W₀ × bool_vec (P.T₂ + P.l₂)
abbrev instance_problem_instance_parameters_2 := node_data_type (k.a * P.I₁ + 1) (k.a * P.I₁ + 1) P.γ₁ P.p_adic_field_data (P.l + 1) (0 + k.a + 1)
abbrev instance_problem_instance_parameters_3 := sigma_pair_index_type (k.a * P.I₁ + 1) (k.a * P.I₁ + 1)
abbrev combined_type_problem_instance_parameters_2 := P.instance_problem_instance_parameters_2 k ⊕ P.instance_problem_instance_parameters_3 k × bool_vec (P.l + 1)
abbrev α := 0 + k.K * P.no
abbrev combined_type_problem_instance_parameters_3 := node_data_type (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) P.γ₂ P.weight_eq P.l₂ (P.α k + k.a + 1) ⊕
  sigma_pair_index_type (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) × bool_vec P.l₂
abbrev bundle (ε : bool_vec P.T' × bool_vec (P.l + 1) ≃+ bool_vec P.T)
    (ψ : (bool_vec P.T × Fin (P.H + 1) × Fin P.π → Fin P.b → F) → bool_vec P.T × Fin (P.H + 1) × Fin P.π →
      bool_vec P.T × (Fin (P.H + 1) × Fin P.π ⊕ Fin P.quadratic_fourier_condition))
    (cn : Fin (P.H + 1) × Fin P.π ⊕ Fin P.option_eval_logheight × Bool ⊕ Fin P.semiconj_map ↪ bool_vec P.T) : complex_structure_circuit_complexity_encoding :=
  ⟨P.T', P.l, P.T, P.H, P.π, P.b, P.quadratic_fourier_condition, P.option_eval_logheight, P.semiconj_map, P.k₀, ε, P.W_x_T_l, P.instance_problem_instance_parameters_2 k, P.instance_problem_instance_parameters_3 k, ψ, cn⟩
def i₁ := 1 + k.e * P.I₁
def k₁ := k.e * P.I₂ + 1
def total_index_bound := P.i₁ k + (P.H + 1) * P.k₁ k
def dual_pair_separation : Frame := ⟨fun j => if j = 0 then P.h else if j < P.i₁ k then P.eq_pow_two_4 else if j < P.total_index_bound k then P.eq_pow_two_2 else P.h,
  P.D, P.s, P.Δ, P.D_positive⟩
def n₁ := (0 + 3) ^ 2 * P.y * 2 ^ P.T'
def y₂ := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ * (k.K * 2 ^ (P.l + 1) * log_cubed_bound (2 ^ (P.l + 1)) * P.q₁ ^ 50)
def y_two_alt := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ *
  ((0 + k.a + 1) * 2 ^ (P.l + 1) + 2 * (k.K * 2 ^ (P.l + 1) * log_cubed_bound (2 ^ (P.l + 1))))
def n₂ := (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ P.T₂
def scaled_n2_term := 2 ^ (k.a * P.I₂) * P.n₂ k
def complex_bound_term := (k.a * P.I₂ + 2) * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ *
  ((P.α k + k.a + 1) * 2 ^ P.l₂ + 2 * (k.K * 2 ^ P.l₂ * log_cubed_bound (2 ^ P.l₂)))
def q₂ := 10 ^ 5 + 4 * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ + P.weight_eq + (P.α k + k.a + 1) * (P.l₂ + (k.a * P.I₂ + 1))
def idx_2 (b : Bool) := cond b P.eq_pow_two_5 P.eq_pow_two_6
def scaled_card_term := 2 ^ (P.T₂ + P.l₂) * card (P.combined_type_problem_instance_parameters_2 k)
def S_bound (b : Bool) := 2 * P.idx_2 b * 2 ^ (k.a * P.I₂ + 1) * (P.q₂ k + 3 * P.Λ) ^ 1020 + P.scaled_n2_term k +
  10 ^ 6 * (P.idx_2 b * card (P.combined_type_problem_instance_parameters_3 k) + P.scaled_card_term k + 1) * (P.Λ + P.l₂ + 1) ^ 3
def linear_combination_problem_instance_parameters := P.W₀ * P.eq_pow_two_6 + P.weight_bracket_coefficients * P.eq_pow_two_5
def product_cardinality_term := card P.W_x_T_l * card (P.instance_problem_instance_parameters_3 k) * 2 ^ (P.l + 1)
def p₁ : box_parameter := ⟨0, 0, P.product_cardinality_term k, 0, P.product_cardinality_term k⟩
def p₂ : box_parameter := ⟨k.e * P.I₂, 0, 10 ^ 6 * (P.W₀ * (P.S_bound k false + P.eq_pow_two_6 * card (P.combined_type_problem_instance_parameters_3 k) + P.scaled_n2_term k + (k.e * P.I₂ + 1) * P.T) +
    P.weight_bracket_coefficients * (P.S_bound k true + P.eq_pow_two_5 * card (P.combined_type_problem_instance_parameters_3 k) + P.scaled_n2_term k + P.scaled_card_term k) + (k.e * P.I₂ + 1) * P.T ^ 2) + 2 * P.x₂ * P.T ^ 4,
  P.x₂ * P.T ^ 2, P.W₀ * (P.scaled_n2_term k + P.eq_pow_two_6 * card (P.combined_type_problem_instance_parameters_3 k) + 3 * P.T) +
    P.weight_bracket_coefficients * (P.scaled_n2_term k + P.scaled_card_term k + P.eq_pow_two_5 * card (P.combined_type_problem_instance_parameters_3 k) + 3 * P.T)⟩
def p₃ : box_parameter := ⟨1, P.linear_combination_problem_instance_parameters * P.ceil_t_pow, 10 * (P.linear_combination_problem_instance_parameters * P.ceil_t_pow + 1), 0, P.linear_combination_problem_instance_parameters * P.ceil_t_pow + 1⟩
def pre : box_parameter := P.p₁ k + (P.p₂ k + P.p₃)
def Schanuel_constants := Nat.log 2 P.T + 1
def weighted_assignment_eval (u : ℕ) : box_parameter := bound_tuple_constructor scaled_product_le_c_m_sq_c_le_one.C₂ scaled_product_le_c_m_sq_c_le_one.K P.Schanuel_constants P.v u + ⟨0, 0, 0, P.v / u * (P.T + P.T + P.T) ^ 11, 0⟩
def sum_problem_instance_parameters := P.scaled_n2_term k + P.scaled_card_term k
def tuple_x : box_parameter := ⟨P.lam, P.z ^ 2 * P.lam * scaled_product_le_c_m_sq_c_le_one.K * P.v, P.z ^ 2 * P.lam * scaled_product_le_c_m_sq_c_le_one.K * P.v * (P.kt + 1) ^ 2, 0,
  P.z ^ 2 * P.lam * P.v⟩
def bounded_function_finset : box_parameter := P.weighted_assignment_eval scaled_product_le_c_m_sq_c_le_one (2 ^ (P.l + 1)) + (P.weighted_assignment_eval scaled_product_le_c_m_sq_c_le_one (P.sum_problem_instance_parameters k) + P.tuple_x scaled_product_le_c_m_sq_c_le_one)
def p : box_parameter := P.bounded_function_finset k scaled_product_le_c_m_sq_c_le_one + ⟨0, (P.pre k).S + (P.pre k).cm, (P.pre k).s + (P.pre k).S, (P.pre k).α, 0⟩
def r := P.total_index_bound k + 1 + (P.H + 1) * (P.p k scaled_product_le_c_m_sq_c_le_one).pair_sup
abbrev define_val_composition (φ : (Fin (8 * P.n + 8) → F) → SignType × ℤ) : Val :=
  (Val.mk_interval (P.total_index_bound k + 1) ((P.H + 1) * (P.p k scaled_product_le_c_m_sq_c_le_one).pair_sup) φ).derivation_finite_sum_bound (Val.mk_interval 0 (P.total_index_bound k + 1) (sign_type_with_integer P.d))
end large_params_struct

structure sieve_parameter_conditions (k : natural_params_struct) (scaled_product_le_c_m_sq_c_le_one : extended_params_struct) (P : large_params_struct) : Prop where
  one_le_I1 : 1 ≤ P.I₁
  three_le_two_pow_I1 : 0 + 3 ≤ 2 ^ P.I₁
  one_le_Co_choice_cardinality_bounds_2 : 1 ≤ P.Co
  K_Co_le : k.K * P.Co ≤ P.theta_span_condition_cyclotomic_field_height_bounds
  n0_pow3_le_no : k.n₀ * (P.Co + P.theta_span_condition_cyclotomic_field_height_bounds) ^ 3 ≤ P.no
  no_divides_two_pow : P.no ∣ 2 ^ (P.l + 1)
  K_no_le_two_pow : k.K * P.no ≤ 2 ^ (P.l + 1)
  K_Co_no_le_D1 : k.K * (P.Co + P.theta_span_condition_cyclotomic_field_height_bounds) * P.no ≤ P.D₁
  one_le_gamma1 : 1 ≤ P.γ₁
  gamma1_le_two_pow_I1 : P.γ₁ ≤ 2 ^ P.I₁
  six561_a_I1_lt_pow : 6561 + k.a * P.I₁ < 2 ^ P.p_adic_field_data
  two_pow_aI1_gamma1_le_two_pow_l : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1)
  linear_sum_le_q1 : 6561 + k.a * P.I₁ + P.p_adic_field_data ≤ P.q₁
  a_plus_1000_le_q1 : 0 + k.a + 1000 ≤ P.q₁
  l_plus_one_le_q1 : P.l + 1 ≤ P.q₁
  exp_l_times_expression_le_y : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.semiconj_map) ≤ P.y
  nine_times_y_times_exp_le_T_prime : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T'
  exp_k_a_I1_times_sigma1_le_n1 : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁
  c1_plus_exp_times_n1_times_poly_le : P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * log_cubed_bound (2 ^ (P.l + 1))) + 3) + P.s ≤ P.eq_pow_two_4
  opaque_predicate_holds_for_scaled_count : (make_partition_params k.K P.Co P.theta_span_condition_cyclotomic_field_height_bounds (P.l + 1)).tendsto_cubic_bound P.eq_pow_two_4 (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁
  double_linear_exponential_bound : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.semiconj_map) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.W_x_T_l) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁)
  parameter_y_at_least_one : 1 ≤ P.y
  norm_quotient_bound : 0 < P.D₁
  D1 : P.D₁ ≤ P.D
  hH : P.h ≤ P.eq_pow_two_4
  HH : P.eq_pow_two_4 ≤ P.eq_pow_two_2
  l1 : 0 < P.q
  height_2_decomposition : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π
  height_2_forces_zero : (P.H + 1) * P.π + P.option_eval_logheight * 2 + P.semiconj_map ≤ 2 ^ P.T
  decompose_height4_element : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.quadratic_fourier_condition
  counting_function_upper_bound_choice_cardinality_bounds : P.quadratic_fourier_condition ≤ (P.H + 1) * P.π
  height_plus_one_le_two_pow_bit : P.H + 1 ≤ 2 ^ P.b
  bit_length_le_threshold : P.b ≤ P.T
  valuation_subring_integral : 10 ^ 8 ≤ P.T
  g23_has_valuation_one : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T
  product_le_exponential : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.option_eval_logheight * 2 ^ P.T)
  card_le_two_pow_threshold : card (P.instance_problem_instance_parameters_3 k) ≤ 2 ^ P.T
  complex_expression_le_bound : (P.k₀ + k.e * P.I₁ + P.option_eval_logheight + P.semiconj_map + (P.H + 1) * (P.π + card P.W_x_T_l *
      (2 ^ (k.a * P.I₁ + 1) + card (P.instance_problem_instance_parameters_2 k) + card (P.instance_problem_instance_parameters_3 k)) + 1)) * (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.p_adic_field_data +
      (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.witt_index_inr_inr_inr_inl
  bound_le_two_pow_threshold : P.witt_index_inr_inr_inr_inl ≤ 2 ^ P.T
  choice_I2_lower_bound : 1 ≤ P.I₂
  choice_alpha_exponential_bound : P.α k + 3 ≤ 2 ^ P.I₂
  choice_lower_bound : 1 ≤ P.index_type_d
  choice_K_times_bound_choice_cardinality_bounds_2 : k.K * P.index_type_d ≤ P.eq_pow_two_3
  choice_n0_cubic_bound : k.n₀ * (P.index_type_d + P.eq_pow_two_3) ^ 3 ≤ P.upper_triangular_forces_zero_column
  choice_divides_power_of_two : P.upper_triangular_forces_zero_column ∣ 2 ^ P.l₂
  choice_K_times_bound_choice_cardinality_bounds_3 : k.K * P.upper_triangular_forces_zero_column ≤ 2 ^ P.l₂
  choice_triple_product_bound_choice_cardinality_bounds_2 : k.K * (P.index_type_d + P.eq_pow_two_3) * P.upper_triangular_forces_zero_column ≤ P.D₁
  gamma_two_lower_bound : 1 ≤ P.γ₂
  gamma_two_upper_bound : P.γ₂ ≤ 2 ^ P.I₂
  exponential_growth_bound_choice_cardinality_bounds : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.weight_eq
  y_two_lower_bound : 1 ≤ P.y₂ k
  cardinality_bounded_by_y_two : card (P.combined_type_problem_instance_parameters_2 k) ≤ P.y₂ k
  alpha_y_two_exponential_bound : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂
  sigma_three_exponential_bound : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k
  composite_upper_bound : P.c₂ + P.W₀ * 2 ^ P.T * P.scaled_n2_term k * (4 * (k.K * 2 ^ P.l₂ * log_cubed_bound (2 ^ P.l₂)) + 3) + P.s ≤ P.eq_pow_two_2
  predicate_application : (make_partition_params k.K P.index_type_d P.eq_pow_two_3 P.l₂).tendsto_cubic_bound P.eq_pow_two_2 (P.W₀ * 2 ^ P.T * P.scaled_n2_term k) P.σ₂
  n_two_gamma_two_inequality : 2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.combined_type_problem_instance_parameters_2 k) * 2 ^ P.T₂)) ≤ P.eq_pow_two_6 * (2 ^ (k.a * P.I₂ + 1) * P.γ₂)
  sixteen_a_exponential_bound : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.eq_pow_two_5 * 2 ^ (k.a * P.I₂ + 1)
  uniform_lambda_bound : ∀ b, 2 * (P.idx_2 b * (2 ^ (k.a * P.I₂ + 1) + card (P.combined_type_problem_instance_parameters_3 k)) + P.scaled_card_term k + 1) ≤ 2 ^ P.Λ
  lambda_bound : P.scaled_n2_term k < 2 ^ P.Λ
  q_two_lambda_bound : P.q₂ k ≤ 2 ^ P.Λ
  sigma_two_sigma_three_bound : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.weight_bracket_coefficients * 2 ^ P.T)
  t_power_five_bound : (P.W₀ + P.weight_bracket_coefficients + 1) * P.T ^ 5 ≤ P.x₂
  x2_le_two_pow_T : P.x₂ ≤ 2 ^ P.T
  W0_times_le_two_pow_T : P.W₀ * P.scaled_n2_term k ≤ 2 ^ P.T
  c_plus_times_two_pow_T_le_c2 : P.c + P.product_cardinality_term k * 2 ^ P.T ≤ P.c₂
  d1 : P.D₁ * P.complex_bound_term k + P.complex_bound_term k < 2 ^ P.d
  d2 : 2 ^ P.d ≤ P.D
  d3 : card (P.combined_type_problem_instance_parameters_3 k) + (P.total_index_bound k + 1) * (P.d + 1) + 3 ≤ P.ceil_t_pow
  two_le_W3_two_pow_2 : 2 * P.linear_combination_problem_instance_parameters ≤ P.W₃ * 2 ^ (2 * P.ceil_t_pow)
  complex_sum_le : P.c + (P.product_cardinality_term k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.linear_combination_problem_instance_parameters * P.ceil_t_pow + 1) * 2 ^ P.T + P.s ≤ P.eq_pow_two_2
  x1 : 1 ≤ P.C₀
  C0prime_lower_bound : 32 * (scaled_product_le_c_m_sq_c_le_one.x + 1 + 1) * (P.C₀ + scaled_product_le_c_m_sq_c_le_one.β) ≤ P.C₀'
  n0_cubed_le_n : scaled_product_le_c_m_sq_c_le_one.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n
  delta_le_v0_times_2T : P.Δ ≤ P.v₀ * 2 ^ P.T
  choice_dimension_positive : 0 < P.n
  n_le_T_choice_cardinality_bounds_2 : P.n ≤ P.T
  C_h_le_C0_v0_2T : 256 * scaled_product_le_c_m_sq_c_le_one.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T
  C_squared_le_C0 : 512 * scaled_product_le_c_m_sq_c_le_one.C ^ 2 ≤ P.C₀
  C0prime_lower_bound_refined : 256 * scaled_product_le_c_m_sq_c_le_one.C ^ 2 * (scaled_product_le_c_m_sq_c_le_one.x + 2) * (P.C₀ + scaled_product_le_c_m_sq_c_le_one.β) ≤ P.C₀'
  sum_times_n_le_D : (P.C₀ + P.C₀' + scaled_product_le_c_m_sq_c_le_one.β) * P.n ≤ P.D
  threeT_pow_C2_le_2l : (P.T + P.T + P.T) ^ scaled_product_le_c_m_sq_c_le_one.C₂ ≤ 2 ^ (P.l + 1)
  card_times_2l_le_v : (card P.W_x_T_l * card (P.instance_problem_instance_parameters_3 k) + (P.π + (P.quadratic_fourier_condition + (P.option_eval_logheight * 2 + P.semiconj_map)))) * 2 ^ (P.l + 1) ≤ P.v
  exp_3T4_C2_le_v : 2 ^ (3 * P.T / 4 + scaled_product_le_c_m_sq_c_le_one.C₂) * 2 ^ (P.l + 1) ≤ P.v
  C2_v0_le_v : scaled_product_le_c_m_sq_c_le_one.C₂ * P.v₀ ≤ P.v
  C2_v_le_2T : scaled_product_le_c_m_sq_c_le_one.C₂ * P.v ≤ 2 ^ P.T
  triple_T_pow_c2_le : (P.T + P.T + P.T) ^ scaled_product_le_c_m_sq_c_le_one.C₂ ≤ P.sum_problem_instance_parameters k
  w0_plus_times_le_v : (P.W₀ + P.weight_bracket_coefficients) * P.sum_problem_instance_parameters k ≤ P.v
  pow_exp_3T_over4_plus_C2_times_le_v : 2 ^ (3 * P.T / 4 + scaled_product_le_c_m_sq_c_le_one.C₂) * P.sum_problem_instance_parameters k ≤ P.v
  le_T_choice_cardinality_bounds : P.ceil_t_pow ≤ P.T
  sq_le_z_pow_eprime : P.ceil_t_pow ^ 2 ≤ P.z ^ scaled_product_le_c_m_sq_c_le_one.e'
  C3_le_z_choice_cardinality_bounds_2 : scaled_product_le_c_m_sq_c_le_one.C₃ ≤ P.z
  log2T_plus2_pow_C3_le_lam_choice_cardinality_bounds_2 : (Nat.log 2 P.T + 2) ^ scaled_product_le_c_m_sq_c_le_one.C₃ ≤ P.lam
  C3_times_n_plus_log2T_sq_le_kt : scaled_product_le_c_m_sq_c_le_one.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt
  W3_pow_2_times_plus1_le_v : P.W₃ * 2 ^ (2 * P.ceil_t_pow) * (P.ceil_t_pow + 1) ≤ P.v
  pow_exp_T_half_plus_2_plus_kt_times_T_pow_C3_le_v : 2 ^ (P.T / 2 + 2 * P.ceil_t_pow + P.kt) * P.T ^ scaled_product_le_c_m_sq_c_le_one.C₃ ≤ P.v
  C3_times_v0_le_v : scaled_product_le_c_m_sq_c_le_one.C₃ * P.v₀ ≤ P.v
  z_sq_times_lam_times_v_le_2_pow_T : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T
  two_le_2 : 2 ≤ P.ceil_t_pow
  fin : ∀ ε ψ cn φ, (∀ v, |(φ v).2| ≤ (P.D : ℤ)) → complex_constraint_structure (P.bundle k ε ψ cn) (P.define_val_composition k scaled_product_le_c_m_sq_c_le_one φ) (P.dual_pair_separation k) (P.p k scaled_product_le_c_m_sq_c_le_one) P.y (k.e * P.I₁)
    (P.k₁ k) (P.r k scaled_product_le_c_m_sq_c_le_one) P.h P.h₀ P.witt_index_inr_inr_inr_inl (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.y_two_alt k) P.g P.m₁ P.m₃
    P.tower_function_growth_tower_construction P.w P.eta_to_fourth

end
end entropy_decomposition_determinant.circuit_complexity_encoding
