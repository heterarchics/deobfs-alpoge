import Proofs.number_field_height_structure

noncomputable section
namespace bounded_height_framework_2.F
open NumberField Module bounded_height_framework_2.number_field_data MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

namespace solution_constraints_structure
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : solution_constraints_structure F r)

theorem M1_factorization : (R.M₁ : 𝓞 F) = (R.multi_index_sub_add_single : 𝓞 F) ^ r * (R.pointwise_subset_of_family_eq : 𝓞 F) ^ r * R.nonarchimedean_valuation_sum_bound * R.nb * R.primrec_composition_preserves_relation := by
  simp only [M₁]; push_cast; ring

theorem mu_equals_M0_times_M1 : (R.μ : 𝓞 F) = (R.M₀ : 𝓞 F) * R.M₁ := by
  simp only [μ]; push_cast; ring

theorem threshold_k : R.α ^ r * (R.U * R.a₁) = (R.M₁ : 𝓞 F) * R.a := by
  have a_prime_decomposition : (R.nonarchimedean_valuation_sum_bound : 𝓞 F) * R.a = R.U * R.a₂ := R.a_prime_decomposition
  have hz : R.ζ ^ r * R.α ^ r = (R.multi_index_sub_add_single : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  rw [M1_factorization]; simp only [a₁]
  linear_combination (R.U * (R.pointwise_subset_of_family_eq : 𝓞 F) ^ r * R.nb * R.primrec_composition_preserves_relation * R.a₂) * hz -
    ((R.multi_index_sub_add_single : 𝓞 F) ^ r * (R.pointwise_subset_of_family_eq : 𝓞 F) ^ r * R.nb * R.primrec_composition_preserves_relation) * a_prime_decomposition

theorem beta_r_times_V_b1_eq_M1_c_minus_a : R.β ^ r * (R.V * R.b₁) = (R.M₁ : 𝓞 F) * (R.c - R.a) := by
  have b_prime_decomposition : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.b_prime_decomposition
  have hx : R.ξ ^ r * R.β ^ r = (R.pointwise_subset_of_family_eq : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  rw [M1_factorization]; simp only [b₁]
  linear_combination (R.V * (R.multi_index_sub_add_single : 𝓞 F) ^ r * R.nonarchimedean_valuation_sum_bound * R.primrec_composition_preserves_relation * R.b₂) * hx -
    ((R.multi_index_sub_add_single : 𝓞 F) ^ r * (R.pointwise_subset_of_family_eq : 𝓞 F) ^ r * R.nonarchimedean_valuation_sum_bound * R.primrec_composition_preserves_relation) * b_prime_decomposition

theorem W_c1_eq_M1_c : R.W * R.c₁ = (R.M₁ : 𝓞 F) * R.c := by
  have aeval_tower_composition_algebra_tower_analytic_eval : (R.primrec_composition_preserves_relation : 𝓞 F) * R.c = R.W * R.c₂ := R.aeval_tower_composition_algebra_tower_analytic_eval
  rw [M1_factorization]; simp only [c₁]
  linear_combination -((R.multi_index_sub_add_single : 𝓞 F) ^ r * (R.pointwise_subset_of_family_eq : 𝓞 F) ^ r * R.nonarchimedean_valuation_sum_bound * R.nb) * aeval_tower_composition_algebra_tower_analytic_eval

end solution_constraints_structure

section
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : solution_constraints_structure F r)

theorem eval_alpha_eq : solution_vector R finite_index_full_lattice.forall_from_sigma_predicate = R.α := rfl
theorem eval_beta_eq : solution_vector R finite_index_full_lattice.weight_of_pair = R.β := rfl
theorem eval_u_eq : solution_vector R finite_index_full_lattice.coefficient_zero_on_inr = (R.μ : 𝓞 F) * R.U * R.a₁ := rfl
theorem eval_v_eq : solution_vector R finite_index_full_lattice.index_three = (R.μ : 𝓞 F) * R.V * R.b₁ := rfl
theorem eval_a_eq : solution_vector R finite_index_full_lattice.a = (R.μ : 𝓞 F) * R.M₁ * R.a := rfl
theorem eval_b_eq : solution_vector R finite_index_full_lattice.b = (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a) := rfl
theorem eval_c_eq : solution_vector R finite_index_full_lattice.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
theorem eval_m_eq : solution_vector R finite_index_full_lattice.m = (R.μ : 𝓞 F) ^ 2 := rfl
theorem eval_s_eq : solution_vector R finite_index_full_lattice.s = R.t₀ := rfl
theorem eval_t_eq : solution_vector R finite_index_full_lattice.t = R.s₀ + R.t₀ := rfl
theorem eval_phi_eq : solution_vector R finite_index_full_lattice.teichmuller_product = R.φ := rfl
theorem eval_q0_eq : solution_vector R (finite_index_full_lattice.q 0) = R.t' * R.c₁ := rfl
theorem eval_q1_eq : solution_vector R (finite_index_full_lattice.q 1) = R.s' * R.c₁ := rfl
theorem eval_q2_eq : solution_vector R (finite_index_full_lattice.q 2) = R.t' * R.a₁ - R.s' * R.b₁ := rfl

theorem aeval_r0_eq_U : aeval (solution_vector R) (power_sum_product_bound r 0) = R.U := by
  simp only [power_sum_product_bound, map_prod, map_pow, aeval_X]; rfl
theorem aeval_r1_eq_V : aeval (solution_vector R) (power_sum_product_bound r 1) = R.V := by
  simp only [power_sum_product_bound, map_prod, map_pow, aeval_X]; rfl
theorem aeval_eq_W : aeval (solution_vector R) (power_sum_product_bound r 2) = R.W := by
  simp only [power_sum_product_bound, map_prod, map_pow, aeval_X]; rfl
theorem aeval_eq_phi : aeval (solution_vector R) (modified_energy_functional r) = R.φ := by
  simp only [modified_energy_functional, Fin.prod_univ_three, map_mul, map_prod, map_pow, aeval_X]; rfl

theorem aeval_rel_zero_eq_zero : aeval (solution_vector R) (rel r 0) = 0 := by
  have e : rel r 0 = X finite_index_full_lattice.coefficient_zero_on_inr - power_sum_product_bound r 0 * (power_sum_product_bound r 2 * X (finite_index_full_lattice.q 1) + X finite_index_full_lattice.weight_of_pair ^ r * power_sum_product_bound r 1 * X (finite_index_full_lattice.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aeval_r0_eq_U, aeval_r1_eq_V, aeval_eq_W, eval_u_eq, eval_q1_eq,
    eval_q2_eq, eval_beta_eq, solution_constraints_structure.s', solution_constraints_structure.t']
  linear_combination (R.U * R.a₁) * R.mu_equals_M0_times_M1 - (R.U * R.a₁ * (R.M₁ : 𝓞 F)) * R.derivation_mul_valuation_bound_valuation_quadratic_form_bounds -
    (R.U * ((R.s₀ + R.t₀) * R.a₁)) * R.W_c1_eq_M1_c + (R.U * ((R.s₀ + R.t₀) * R.a₁) - R.U * R.t₀ * R.a₁) * R.beta_r_times_V_b1_eq_M1_c_minus_a

theorem aeval_rel_one_eq_zero : aeval (solution_vector R) (rel r 1) = 0 := by
  have e : rel r 1 = X finite_index_full_lattice.index_three - power_sum_product_bound r 1 * (power_sum_product_bound r 2 * X (finite_index_full_lattice.q 0) - X finite_index_full_lattice.forall_from_sigma_predicate ^ r * power_sum_product_bound r 0 * X (finite_index_full_lattice.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aeval_r0_eq_U, aeval_r1_eq_V, aeval_eq_W, eval_v_eq, eval_q0_eq,
    eval_q2_eq, eval_alpha_eq, solution_constraints_structure.s', solution_constraints_structure.t']
  linear_combination (R.V * R.b₁) * R.mu_equals_M0_times_M1 - (R.V * R.b₁ * (R.M₁ : 𝓞 F)) * R.derivation_mul_valuation_bound_valuation_quadratic_form_bounds -
    (R.V * R.t₀ * R.b₁) * R.W_c1_eq_M1_c + (R.V * R.t₀ * R.b₁ - R.V * (R.s₀ + R.t₀) * R.b₁) * R.threshold_k

theorem aeval_rel_two_eq_zero : aeval (solution_vector R) (rel r 2) = 0 := by
  have e : rel r 2 = X finite_index_full_lattice.a - X finite_index_full_lattice.forall_from_sigma_predicate ^ r * X finite_index_full_lattice.coefficient_zero_on_inr := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, eval_a_eq, eval_alpha_eq, eval_u_eq]
  linear_combination (-(R.μ : 𝓞 F)) * R.threshold_k

theorem aeval_rel_three_eq_zero : aeval (solution_vector R) (rel r 3) = 0 := by
  have e : rel r 3 = X finite_index_full_lattice.b - X finite_index_full_lattice.weight_of_pair ^ r * X finite_index_full_lattice.index_three := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, eval_b_eq, eval_beta_eq, eval_v_eq]
  linear_combination (-(R.μ : 𝓞 F)) * R.beta_r_times_V_b1_eq_M1_c_minus_a

theorem aeval_rel_four_eq_zero : aeval (solution_vector R) (rel r 4) = 0 := by
  have e : rel r 4 = X finite_index_full_lattice.c - (X finite_index_full_lattice.a + X finite_index_full_lattice.b) := rfl
  rw [e]
  simp only [map_sub, map_add, aeval_X, eval_a_eq, eval_b_eq, eval_c_eq]
  ring

theorem aeval_rel_five_eq_zero : aeval (solution_vector R) (rel r 5) = 0 := by
  have e : rel r 5 = X finite_index_full_lattice.m - (X finite_index_full_lattice.s * X finite_index_full_lattice.b + X finite_index_full_lattice.t * X finite_index_full_lattice.a) := rfl
  rw [e]
  simp only [map_sub, map_add, map_mul, aeval_X, eval_m_eq, eval_s_eq, eval_t_eq, eval_a_eq, eval_b_eq]
  linear_combination (R.μ : 𝓞 F) * R.mu_equals_M0_times_M1 - ((R.μ : 𝓞 F) * R.M₁) * R.derivation_mul_valuation_bound_valuation_quadratic_form_bounds

theorem aeval_rel_six_eq_zero : aeval (solution_vector R) (rel r 6) = 0 := by
  have e : rel r 6 = X finite_index_full_lattice.teichmuller_product - modified_energy_functional r := rfl
  rw [e]
  simp only [map_sub, aeval_X, eval_phi_eq, aeval_eq_phi, sub_self]

end

theorem evaluation_vanishing_condition_holds : polynomial_relations_hold := by
  intro F _ _ r R i
  fin_cases i
  exacts [aeval_rel_zero_eq_zero R, aeval_rel_one_eq_zero R, aeval_rel_two_eq_zero R, aeval_rel_three_eq_zero R, aeval_rel_four_eq_zero R, aeval_rel_five_eq_zero R, aeval_rel_six_eq_zero R]

end bounded_height_framework_2.F
