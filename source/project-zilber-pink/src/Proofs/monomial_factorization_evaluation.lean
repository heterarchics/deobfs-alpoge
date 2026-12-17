import Proofs.number_field_height_structure

noncomputable section
namespace bounded_height_framework.F
open NumberField Module bounded_height_framework.height_bound_monomial_system MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

namespace solution_constraints_structure
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : solution_constraints_structure F r)

theorem M1_factorization : (R.M₁ : 𝓞 F) = (R.property_B_monotone_in_R : 𝓞 F) ^ r * (R.block_extract_lower_right : 𝓞 F) ^ r * R.le_add_dup * R.nb * R.implies_E := by
  simp only [M₁]; push_cast; ring

theorem mu_equals_M0_times_M1 : (R.μ : 𝓞 F) = (R.M₀ : 𝓞 F) * R.M₁ := by
  simp only [μ]; push_cast; ring

theorem threshold_k : R.α ^ r * (R.U * R.a₁) = (R.M₁ : 𝓞 F) * R.a := by
  have idempotent_commutes_with_a : (R.le_add_dup : 𝓞 F) * R.a = R.U * R.a₂ := R.idempotent_commutes_with_a
  have hz : R.ζ ^ r * R.α ^ r = (R.property_B_monotone_in_R : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  rw [M1_factorization]; simp only [a₁]
  linear_combination (R.U * (R.block_extract_lower_right : 𝓞 F) ^ r * R.nb * R.implies_E * R.a₂) * hz -
    ((R.property_B_monotone_in_R : 𝓞 F) ^ r * (R.block_extract_lower_right : 𝓞 F) ^ r * R.nb * R.implies_E) * idempotent_commutes_with_a

theorem finite_intersection_property : R.β ^ r * (R.V * R.b₁) = (R.M₁ : 𝓞 F) * (R.c - R.a) := by
  have prime_bound : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.prime_bound
  have hx : R.ξ ^ r * R.β ^ r = (R.block_extract_lower_right : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  rw [M1_factorization]; simp only [b₁]
  linear_combination (R.V * (R.property_B_monotone_in_R : 𝓞 F) ^ r * R.le_add_dup * R.implies_E * R.b₂) * hx -
    ((R.property_B_monotone_in_R : 𝓞 F) ^ r * (R.block_extract_lower_right : 𝓞 F) ^ r * R.le_add_dup * R.implies_E) * prime_bound

theorem W_c1_eq_M1_c : R.W * R.c₁ = (R.M₁ : 𝓞 F) * R.c := by
  have e_map_i_idempotent : (R.implies_E : 𝓞 F) * R.c = R.W * R.c₂ := R.e_map_i_idempotent
  rw [M1_factorization]; simp only [c₁]
  linear_combination -((R.property_B_monotone_in_R : 𝓞 F) ^ r * (R.block_extract_lower_right : 𝓞 F) ^ r * R.le_add_dup * R.nb) * e_map_i_idempotent

end solution_constraints_structure

section
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : solution_constraints_structure F r)

theorem eval_alpha_eq : solution_vector R lie_algebra_basis_structure.property_z_monotone_in_R = R.α := rfl
theorem eval_beta_eq : solution_vector R lie_algebra_basis_structure.restrict_last_coords = R.β := rfl
theorem eval_u_eq : solution_vector R lie_algebra_basis_structure.coefficient_zero_on_inr = (R.μ : 𝓞 F) * R.U * R.a₁ := rfl
theorem eval_v_eq : solution_vector R lie_algebra_basis_structure.index_three = (R.μ : 𝓞 F) * R.V * R.b₁ := rfl
theorem eval_a_eq : solution_vector R lie_algebra_basis_structure.a = (R.μ : 𝓞 F) * R.M₁ * R.a := rfl
theorem eval_b_eq : solution_vector R lie_algebra_basis_structure.b = (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a) := rfl
theorem eval_c_eq : solution_vector R lie_algebra_basis_structure.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
theorem eval_m_eq : solution_vector R lie_algebra_basis_structure.m = (R.μ : 𝓞 F) ^ 2 := rfl
theorem eval_s_eq : solution_vector R lie_algebra_basis_structure.s = R.t₀ := rfl
theorem eval_t_eq : solution_vector R lie_algebra_basis_structure.t = R.s₀ + R.t₀ := rfl
theorem eval_phi_eq : solution_vector R lie_algebra_basis_structure.min_gap_nnreal = R.φ := rfl
theorem eval_q0_eq : solution_vector R (lie_algebra_basis_structure.q 0) = R.t' * R.c₁ := rfl
theorem eval_q1_eq : solution_vector R (lie_algebra_basis_structure.q 1) = R.s' * R.c₁ := rfl
theorem eval_q2_eq : solution_vector R (lie_algebra_basis_structure.q 2) = R.t' * R.a₁ - R.s' * R.b₁ := rfl

theorem aeval_r0_eq_U : aeval (solution_vector R) (nat_poly_bound_growth_bound_predicates r 0) = R.U := by
  simp only [nat_poly_bound_growth_bound_predicates, map_prod, map_pow, aeval_X]; rfl
theorem aeval_r1_eq_V : aeval (solution_vector R) (nat_poly_bound_growth_bound_predicates r 1) = R.V := by
  simp only [nat_poly_bound_growth_bound_predicates, map_prod, map_pow, aeval_X]; rfl
theorem aeval_eq_W : aeval (solution_vector R) (nat_poly_bound_growth_bound_predicates r 2) = R.W := by
  simp only [nat_poly_bound_growth_bound_predicates, map_prod, map_pow, aeval_X]; rfl
theorem aeval_eq_phi : aeval (solution_vector R) (power_param r) = R.φ := by
  simp only [power_param, Fin.prod_univ_three, map_mul, map_prod, map_pow, aeval_X]; rfl

theorem aeval_rel_zero_eq_zero : aeval (solution_vector R) (rel r 0) = 0 := by
  have e : rel r 0 = X lie_algebra_basis_structure.coefficient_zero_on_inr - nat_poly_bound_growth_bound_predicates r 0 * (nat_poly_bound_growth_bound_predicates r 2 * X (lie_algebra_basis_structure.q 1) + X lie_algebra_basis_structure.restrict_last_coords ^ r * nat_poly_bound_growth_bound_predicates r 1 * X (lie_algebra_basis_structure.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aeval_r0_eq_U, aeval_r1_eq_V, aeval_eq_W, eval_u_eq, eval_q1_eq,
    eval_q2_eq, eval_beta_eq, solution_constraints_structure.s', solution_constraints_structure.t']
  linear_combination (R.U * R.a₁) * R.mu_equals_M0_times_M1 - (R.U * R.a₁ * (R.M₁ : 𝓞 F)) * R.derivation_mul_valuation_bound_valuation_quadratic_form_bounds -
    (R.U * ((R.s₀ + R.t₀) * R.a₁)) * R.W_c1_eq_M1_c + (R.U * ((R.s₀ + R.t₀) * R.a₁) - R.U * R.t₀ * R.a₁) * R.finite_intersection_property

theorem aeval_rel_one_eq_zero : aeval (solution_vector R) (rel r 1) = 0 := by
  have e : rel r 1 = X lie_algebra_basis_structure.index_three - nat_poly_bound_growth_bound_predicates r 1 * (nat_poly_bound_growth_bound_predicates r 2 * X (lie_algebra_basis_structure.q 0) - X lie_algebra_basis_structure.property_z_monotone_in_R ^ r * nat_poly_bound_growth_bound_predicates r 0 * X (lie_algebra_basis_structure.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aeval_r0_eq_U, aeval_r1_eq_V, aeval_eq_W, eval_v_eq, eval_q0_eq,
    eval_q2_eq, eval_alpha_eq, solution_constraints_structure.s', solution_constraints_structure.t']
  linear_combination (R.V * R.b₁) * R.mu_equals_M0_times_M1 - (R.V * R.b₁ * (R.M₁ : 𝓞 F)) * R.derivation_mul_valuation_bound_valuation_quadratic_form_bounds -
    (R.V * R.t₀ * R.b₁) * R.W_c1_eq_M1_c + (R.V * R.t₀ * R.b₁ - R.V * (R.s₀ + R.t₀) * R.b₁) * R.threshold_k

theorem aeval_rel_two_eq_zero : aeval (solution_vector R) (rel r 2) = 0 := by
  have e : rel r 2 = X lie_algebra_basis_structure.a - X lie_algebra_basis_structure.property_z_monotone_in_R ^ r * X lie_algebra_basis_structure.coefficient_zero_on_inr := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, eval_a_eq, eval_alpha_eq, eval_u_eq]
  linear_combination (-(R.μ : 𝓞 F)) * R.threshold_k

theorem aeval_rel_three_eq_zero : aeval (solution_vector R) (rel r 3) = 0 := by
  have e : rel r 3 = X lie_algebra_basis_structure.b - X lie_algebra_basis_structure.restrict_last_coords ^ r * X lie_algebra_basis_structure.index_three := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, eval_b_eq, eval_beta_eq, eval_v_eq]
  linear_combination (-(R.μ : 𝓞 F)) * R.finite_intersection_property

theorem aeval_rel_four_eq_zero : aeval (solution_vector R) (rel r 4) = 0 := by
  have e : rel r 4 = X lie_algebra_basis_structure.c - (X lie_algebra_basis_structure.a + X lie_algebra_basis_structure.b) := rfl
  rw [e]
  simp only [map_sub, map_add, aeval_X, eval_a_eq, eval_b_eq, eval_c_eq]
  ring

theorem aeval_rel_five_eq_zero : aeval (solution_vector R) (rel r 5) = 0 := by
  have e : rel r 5 = X lie_algebra_basis_structure.m - (X lie_algebra_basis_structure.s * X lie_algebra_basis_structure.b + X lie_algebra_basis_structure.t * X lie_algebra_basis_structure.a) := rfl
  rw [e]
  simp only [map_sub, map_add, map_mul, aeval_X, eval_m_eq, eval_s_eq, eval_t_eq, eval_a_eq, eval_b_eq]
  linear_combination (R.μ : 𝓞 F) * R.mu_equals_M0_times_M1 - ((R.μ : 𝓞 F) * R.M₁) * R.derivation_mul_valuation_bound_valuation_quadratic_form_bounds

theorem aeval_rel_six_eq_zero : aeval (solution_vector R) (rel r 6) = 0 := by
  have e : rel r 6 = X lie_algebra_basis_structure.min_gap_nnreal - power_param r := rfl
  rw [e]
  simp only [map_sub, aeval_X, eval_phi_eq, aeval_eq_phi, sub_self]

end

theorem evaluation_vanishing_condition_holds : polynomial_relations_hold := by
  intro F _ _ r R i
  fin_cases i
  exacts [aeval_rel_zero_eq_zero R, aeval_rel_one_eq_zero R, aeval_rel_two_eq_zero R, aeval_rel_three_eq_zero R, aeval_rel_four_eq_zero R, aeval_rel_five_eq_zero R, aeval_rel_six_eq_zero R]

end bounded_height_framework.F
