module
public import Proofs.gaussian_theta_degree_bound
public import Proofs.diophantine_complexity_bound
public import Proofs.poly_degree_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

def bound_exponent_main (N : ℕ) : ℕ :=
  1 + N * (N + 1) ^ (2 * N) * (1 + N * (N * (N + 1) ^ (2 * N))) ^ N

def bound_quadratic_exponent (N : ℕ) : ℕ := 1 + N ^ 2 * (N + 1) ^ N

def bound_cubic_exponent (N : ℕ) : ℕ := 1 + N ^ 3 * bound_quadratic_exponent N

def bound_double_quadratic (N : ℕ) : ℕ :=
  2 * N ^ 2 * (1 + bound_cubic_exponent N + N * (N ^ 2 + 1))

def bound_shifted_quadratic (N : ℕ) : ℕ := N + (N + 2) * (N + 2) + 1

def bound_triple_shifted_quadratic (N : ℕ) : ℕ := 3 * ((N + 2) * (N + 2))

def bound_twice_triangular (d : ℕ) : ℕ := 2 * d * (d + 1)

def bound_factorial_power_gaussian_theta_transformations (N : ℕ) : ℕ := ((N * (N - 1) / 2).factorial ^ N) ^ N

def expr_a (N : ℕ) : ℕ :=
  N * bound_twice_triangular N + 2 * ((N * (N - 1) / 2).factorial ^ N + 1) + bound_twice_triangular N + 1

def expr_b (N : ℕ) : ℕ := bound_twice_triangular N + N + 3

def expr_c (N : ℕ) : ℕ := N * N + 5 * N

def expr_d (N : ℕ) : ℕ := N ^ 3 * (N + 1) ^ N + N + 1

def expr_e (N : ℕ) : ℕ := 2 * N * (N + 1)

def expr_f (N : ℕ) : ℕ :=
  3 * (N + 1) + 39 * ((N + 1) * (N + 1) * (N + 1) * (N + 1))

def expr_g (N : ℕ) : ℕ := (N + 1) ^ N

def expr_h_quadratic (N : ℕ) : ℕ := 3 * N + N * N

def expr_i (N : ℕ) : ℕ :=
  N * expr_h_quadratic N + N * (4 * expr_h_quadratic N)

def expr_j (N a : ℕ) : ℕ := a * (N + 1) + (expr_i N + N + 1)

def expr_k_with_opaque_g (N a : ℕ) : ℕ := 2 * degree_bound_formula_gaussian_theta_transformations_2 N N N N a * N

def expr_l_with_opaque_bh (b h : ℕ → ℕ) (N : ℕ) : ℕ :=
  (1 + (4 + 3 * N) * N) * (h N * (2 * (N * N) + 1)) +
    (N * N + (N * (2 * N + 2) + N * N) + N + b N)

def expr_m_power (N : ℕ) : ℕ := (N + 1) ^ (2 * N)

def expr_n (N : ℕ) : ℕ := expr_m_power N * (1 + N + N * N)

def expr_o (c N : ℕ) : ℕ :=
  (N + 1) + (N + 1) * (2 * (c * (N * N + 1) + (N + 1)) + N * N)

def expr_p_composite_bound (c N : ℕ) : ℕ := N + expr_n N + expr_o c N

def bound_expr_c_N (c N : ℕ) : ℕ := N + N * expr_p_composite_bound c N * (3 * N + 6)

def linear_N_r (N r : ℕ) : ℕ := 2 * N + r + 1

def quadratic_N_p_r (N p r : ℕ) : ℕ := p * (N * N + 2 * linear_N_r N r)

def shifted_quadratic_N_p_r (N p r : ℕ) : ℕ := (1 + N) * quadratic_N_p_r N p r + N

def expr_power_linear_with_shifted_quadratic (N p r : ℕ) : ℕ :=
  N * (N + 1) ^ (2 * N) + N * (2 * N * shifted_quadratic_N_p_r N p r)

def scaled_composite_N_p_r (N p r : ℕ) : ℕ :=
  p * (N * expr_power_linear_with_shifted_quadratic N p r + 2 * linear_N_r N r)

def scaled_sum_N_p_b_r (N p b r : ℕ) : ℕ :=
  b * (N * (scaled_composite_N_p_r N p r + expr_power_linear_with_shifted_quadratic N p r) + 2 * linear_N_r N r)

def full_bound_N_m_p_b_r (N m p b r : ℕ) : ℕ :=
  m * (0 + 2 * linear_N_r N r) + quadratic_N_p_r N p r + shifted_quadratic_N_p_r N p r +
    scaled_composite_N_p_r N p r + scaled_sum_N_p_b_r N p b r

def fc_bound_expr (FC : ℕ → ℕ) (N : ℕ) : ℕ :=
  ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1))

def f_bound_expr (F : ℕ → ℕ) (N : ℕ) : ℕ := (3 * N + 1) * (F N * (2 * N * N + 1))

def pair_polynomial_expr (x : ℕ × ℕ) : ℕ :=
  (2 + 2 * x.1 * ((2 * x.1 + 1) *
    (((x.1 + 1) * (x.1 * (x.2 + x.1) + x.1) + x.1 * x.1) * x.1 + x.1)) +
    2 * ((x.1 + x.1 * x.1 + 1) * ((2 * x.1 + 1) * x.1))) * (x.1 + 1)

def cubic_c0_expression (N c₀ : ℕ) : ℕ :=
  (N * N * (N + 1) + N * N + N) * N + (2 * N * N + 1) * c₀

def max_F_M (F : ℕ → ℕ) (M : ℕ) : ℕ := max M (F M)

def iterated_max_bound (h_finite_cover F₁ F₂ F₃ c₀ F₄ bound_fn_2 iterated_max_bound_fn : ℕ → ℕ) (w_binary_func iterated_max_fn : ℕ → ℕ → ℕ)
    (N a a' : ℕ) : ℕ :=
  let M₁ := max_F_M F₁ (max_F_M h_finite_cover N)
  let M₃ := max_F_M F₃ (max_F_M F₂ M₁)
  let M₄ := max_F_M F₄ M₃
  let M₅ := max M₄ (w_binary_func M₄ (c₀ M₃))
  2 * F₂ M₁ + w_binary_func M₄ (c₀ M₃) + bound_fn_2 M₅ + (2 * iterated_max_bound_fn M₅ * (a + a' + 1) + 1) +
    iterated_max_fn M₅ (c₀ M₃) * (a + a' + 1)

def height_bound_proposition : Prop := height_bound_property_gaussian_theta_transformations bound_exponent_main

def discriminant_bound_proposition : Prop :=
  discriminant_bound_property_gaussian_theta_transformations bound_double_quadratic

def integral_scaling_height_control_proposition : Prop := integral_scaling_with_height_control bound_shifted_quadratic

def integral_scaling_prime_control_proposition : Prop := integral_scaling_with_prime_control bound_triple_shifted_quadratic

def primitive_element_index_bound_proposition : Prop :=
  primitive_element_with_index_bound bound_factorial_power_gaussian_theta_transformations expr_a

def primitive_element_separation_proposition : Prop :=
  primitive_element_with_separation expr_b

def auxiliary_bound_exists_proposition : Prop := auxiliary_bound_exists expr_c

def cone_extension_bound_proposition : Prop := cone_extension_bound_gaussian_theta_transformations expr_d

def separated_element_coefficient_bound_proposition : Prop := separated_element_coefficient_bound expr_e

def prop_h_minpoly_coefficient_height_bound : Prop := minpoly_coefficient_height_bound_gaussian_theta_transformations expr_f

def prop_i_cone_frame_transfer : Prop := cone_frame_transfer expr_g

def prop_j_effective_nullstellensatz_condition : Prop :=
  effective_nullstellensatz_condition_gaussian_theta_transformations expr_i (fun _ => 0) expr_j

def prop_k_witt_vector_existence : Prop := witt_vector_existence_prop expr_k_with_opaque_g (fun _ _ => 0)

def prop_l_bounded_division_data : Prop :=
  ∀ FP frobenius_lift_theta_axioms_bundle kernel_quotient_path_construction symplectic_orbit_axioms_bundle solution_constraints : ℕ → ℕ, primitive_element_with_separation FP → integral_scaling_with_height_control frobenius_lift_theta_axioms_bundle →
    auxiliary_bound_exists kernel_quotient_path_construction → cone_extension_bound_gaussian_theta_transformations symplectic_orbit_axioms_bundle → discriminant_bound_property_gaussian_theta_transformations solution_constraints →
    exists_bounded_division_data (diophantine_complexity_bound.bound FP frobenius_lift_theta_axioms_bundle kernel_quotient_path_construction symplectic_orbit_axioms_bundle solution_constraints)

def prop_m_logarithmic_specialization_bound : Prop :=
  ∀ b h : ℕ → ℕ, separated_element_coefficient_bound b → minpoly_coefficient_height_bound_gaussian_theta_transformations h →
    logarithmic_specialization_bound (expr_l_with_opaque_bh b h)

def prop_n_prime_set_log_bound : Prop :=
  ∀ h : ℕ → ℕ, minpoly_coefficient_height_bound_gaussian_theta_transformations h → prime_set_log_bound fun N => bound_expr_c_N (h N) N

def prop_o_refined_division_data_bound : Prop :=
  ∀ c₀ symplectic_orbit_axioms_bundle FP frobenius_lift_theta_axioms_bundle FS solution_constraints : ℕ → ℕ, primitive_element_with_index_bound c₀ symplectic_orbit_axioms_bundle → integral_scaling_with_prime_control FP →
    bezout_with_height_bound frobenius_lift_theta_axioms_bundle → cone_extension_bound_gaussian_theta_transformations FS → discriminant_bound_property_gaussian_theta_transformations solution_constraints →
    refined_division_data_bound_gaussian_theta_transformations_2 c₀ fun N => full_bound_N_m_p_b_r N (symplectic_orbit_axioms_bundle N) (FP N) (frobenius_lift_theta_axioms_bundle N) (solution_constraints N)

def separated_element_auxiliary_bound_prop : Prop :=
  ∀ b h : ℕ → ℕ, separated_element_coefficient_bound b → minpoly_coefficient_height_bound_gaussian_theta_transformations h →
    auxiliary_bound_with_prime_set fun N _ => fc_bound_expr h N

def implies_shifted_sequence_property : Prop :=
  ∀ h : ℕ → ℕ, minpoly_coefficient_height_bound_gaussian_theta_transformations h → auxiliary_bound_two_data_sets (f_bound_expr h)

def implies_pairwise_composition_property : Prop :=
  ∀ h : ℕ → ℕ, minpoly_coefficient_height_bound_gaussian_theta_transformations h →
    auxiliary_nonzero_determinant_bound fun N => pair_polynomial_expr (N, h N)

def holds_for_gaussian_theta_transformations_2 : Prop := auxiliary_log_inequality_with_prime_set cubic_c0_expression

def complex_convergence_under_hypotheses : Prop :=
  ∀ (h_finite_cover F₁ F₂ F₃ c₀ F₄ bound_fn_2 iterated_max_bound_fn : ℕ → ℕ) (w_binary_func iterated_max_fn : ℕ → ℕ → ℕ),
    height_bound_property_gaussian_theta_transformations h_finite_cover → exists_bounded_division_data F₁ → logarithmic_specialization_bound F₂ →
    prime_set_log_bound F₃ → refined_division_data_bound_gaussian_theta_transformations_2 c₀ F₄ → auxiliary_bound_with_prime_set w_binary_func →
    auxiliary_bound_two_data_sets bound_fn_2 → rational_bezout_existence → auxiliary_nonzero_determinant_bound iterated_max_bound_fn → auxiliary_log_inequality_with_prime_set iterated_max_fn →
    polynomial_vanishing_nonvanishing →
    height_bound_with_specialization (fun n => 2 * (n + 1))
      (fun N _ a a' => iterated_max_bound h_finite_cover F₁ F₂ F₃ c₀ F₄ bound_fn_2 iterated_max_bound_fn w_binary_func iterated_max_fn N a a')

end bounded_height_framework.gaussian_theta_transformations
