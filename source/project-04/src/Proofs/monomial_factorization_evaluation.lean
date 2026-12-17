import Proofs.number_field_height_structure

noncomputable section
namespace bounded_height_framework.F
open NumberField Module bounded_height_framework.number_field_data MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

namespace number_field_structure_algebraic_height_and_house_bound
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : number_field_structure_algebraic_height_and_house_bound F r)

theorem M1_factorization : (R.M₁ : 𝓞 F) = (R.sum_derivations_apply_distributes : 𝓞 F) ^ r * (R.eval_sum_poly : 𝓞 F) ^ r * R.le_add_dup * R.nb * R.implies_E := by
  simp only [M₁]; push_cast; ring

theorem mu_equals_M0_times_M1 : (R.μ : 𝓞 F) = (R.M₀ : 𝓞 F) * R.M₁ := by
  simp only [μ]; push_cast; ring

theorem threshold_k : R.α ^ r * (R.U * R.a₁) = (R.M₁ : 𝓞 F) * R.a := by
  have idempotent_commutes_with_a : (R.le_add_dup : 𝓞 F) * R.a = R.U * R.a₂ := R.idempotent_commutes_with_a
  have hz : R.ζ ^ r * R.α ^ r = (R.sum_derivations_apply_distributes : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  rw [M1_factorization]; simp only [a₁]
  linear_combination (R.U * (R.eval_sum_poly : 𝓞 F) ^ r * R.nb * R.implies_E * R.a₂) * hz -
    ((R.sum_derivations_apply_distributes : 𝓞 F) ^ r * (R.eval_sum_poly : 𝓞 F) ^ r * R.nb * R.implies_E) * idempotent_commutes_with_a

theorem beta_r_times_V_b1_eq_M1_c_minus_a : R.β ^ r * (R.V * R.b₁) = (R.M₁ : 𝓞 F) * (R.c - R.a) := by
  have matrix_dim : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.matrix_dim
  have hx : R.ξ ^ r * R.β ^ r = (R.eval_sum_poly : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  rw [M1_factorization]; simp only [b₁]
  linear_combination (R.V * (R.sum_derivations_apply_distributes : 𝓞 F) ^ r * R.le_add_dup * R.implies_E * R.b₂) * hx -
    ((R.sum_derivations_apply_distributes : 𝓞 F) ^ r * (R.eval_sum_poly : 𝓞 F) ^ r * R.le_add_dup * R.implies_E) * matrix_dim

theorem W_c1_eq_M1_c : R.W * R.c₁ = (R.M₁ : 𝓞 F) * R.c := by
  have eval_map_algebraMap_commutes_congruence_valuation_properties : (R.implies_E : 𝓞 F) * R.c = R.W * R.c₂ := R.eval_map_algebraMap_commutes_congruence_valuation_properties
  rw [M1_factorization]; simp only [c₁]
  linear_combination -((R.sum_derivations_apply_distributes : 𝓞 F) ^ r * (R.eval_sum_poly : 𝓞 F) ^ r * R.le_add_dup * R.nb) * eval_map_algebraMap_commutes_congruence_valuation_properties

end number_field_structure_algebraic_height_and_house_bound

section
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : number_field_structure_algebraic_height_and_house_bound F r)

theorem eval_alpha_eq : solution_vector R join_of_ring_hom_ranges.index_zero_index_type_convenience = R.α := rfl
theorem eval_beta_eq : solution_vector R join_of_ring_hom_ranges.weight_of_pair = R.β := rfl
theorem eval_u_eq : solution_vector R join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J = (R.μ : 𝓞 F) * R.U * R.a₁ := rfl
theorem eval_v_eq : solution_vector R join_of_ring_hom_ranges.index_three = (R.μ : 𝓞 F) * R.V * R.b₁ := rfl
theorem eval_a_eq : solution_vector R join_of_ring_hom_ranges.a = (R.μ : 𝓞 F) * R.M₁ * R.a := rfl
theorem eval_b_eq : solution_vector R join_of_ring_hom_ranges.b = (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a) := rfl
theorem eval_c_eq : solution_vector R join_of_ring_hom_ranges.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
theorem eval_m_eq : solution_vector R join_of_ring_hom_ranges.m = (R.μ : 𝓞 F) ^ 2 := rfl
theorem eval_s_eq : solution_vector R join_of_ring_hom_ranges.s = R.t₀ := rfl
theorem eval_t_eq : solution_vector R join_of_ring_hom_ranges.t = R.s₀ + R.t₀ := rfl
theorem eval_phi_eq : solution_vector R join_of_ring_hom_ranges.teichmuller_product = R.φ := rfl
theorem eval_q0_eq : solution_vector R (join_of_ring_hom_ranges.q 0) = R.t' * R.c₁ := rfl
theorem eval_q1_eq : solution_vector R (join_of_ring_hom_ranges.q 1) = R.s' * R.c₁ := rfl
theorem eval_q2_eq : solution_vector R (join_of_ring_hom_ranges.q 2) = R.t' * R.a₁ - R.s' * R.b₁ := rfl

theorem aeval_r0_eq_U : aeval (solution_vector R) (power_2 r 0) = R.U := by
  simp only [power_2, map_prod, map_pow, aeval_X]; rfl
theorem aeval_r1_eq_V : aeval (solution_vector R) (power_2 r 1) = R.V := by
  simp only [power_2, map_prod, map_pow, aeval_X]; rfl
theorem aeval_eq_W : aeval (solution_vector R) (power_2 r 2) = R.W := by
  simp only [power_2, map_prod, map_pow, aeval_X]; rfl
theorem aeval_eq_phi : aeval (solution_vector R) (modified_energy_functional r) = R.φ := by
  simp only [modified_energy_functional, Fin.prod_univ_three, map_mul, map_prod, map_pow, aeval_X]; rfl

theorem aeval_rel_zero_eq_zero : aeval (solution_vector R) (rel r 0) = 0 := by
  have e : rel r 0 = X join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J - power_2 r 0 * (power_2 r 2 * X (join_of_ring_hom_ranges.q 1) + X join_of_ring_hom_ranges.weight_of_pair ^ r * power_2 r 1 * X (join_of_ring_hom_ranges.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aeval_r0_eq_U, aeval_r1_eq_V, aeval_eq_W, eval_u_eq, eval_q1_eq,
    eval_q2_eq, eval_beta_eq, number_field_structure_algebraic_height_and_house_bound.s', number_field_structure_algebraic_height_and_house_bound.t']
  linear_combination (R.U * R.a₁) * R.mu_equals_M0_times_M1 - (R.U * R.a₁ * (R.M₁ : 𝓞 F)) * R.derivation_mul_valuation_bound_valuation_quadratic_form_bounds -
    (R.U * ((R.s₀ + R.t₀) * R.a₁)) * R.W_c1_eq_M1_c + (R.U * ((R.s₀ + R.t₀) * R.a₁) - R.U * R.t₀ * R.a₁) * R.beta_r_times_V_b1_eq_M1_c_minus_a

theorem aeval_rel_one_eq_zero : aeval (solution_vector R) (rel r 1) = 0 := by
  have e : rel r 1 = X join_of_ring_hom_ranges.index_three - power_2 r 1 * (power_2 r 2 * X (join_of_ring_hom_ranges.q 0) - X join_of_ring_hom_ranges.index_zero_index_type_convenience ^ r * power_2 r 0 * X (join_of_ring_hom_ranges.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aeval_r0_eq_U, aeval_r1_eq_V, aeval_eq_W, eval_v_eq, eval_q0_eq,
    eval_q2_eq, eval_alpha_eq, number_field_structure_algebraic_height_and_house_bound.s', number_field_structure_algebraic_height_and_house_bound.t']
  linear_combination (R.V * R.b₁) * R.mu_equals_M0_times_M1 - (R.V * R.b₁ * (R.M₁ : 𝓞 F)) * R.derivation_mul_valuation_bound_valuation_quadratic_form_bounds -
    (R.V * R.t₀ * R.b₁) * R.W_c1_eq_M1_c + (R.V * R.t₀ * R.b₁ - R.V * (R.s₀ + R.t₀) * R.b₁) * R.threshold_k

theorem aeval_rel_two_eq_zero : aeval (solution_vector R) (rel r 2) = 0 := by
  have e : rel r 2 = X join_of_ring_hom_ranges.a - X join_of_ring_hom_ranges.index_zero_index_type_convenience ^ r * X join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, eval_a_eq, eval_alpha_eq, eval_u_eq]
  linear_combination (-(R.μ : 𝓞 F)) * R.threshold_k

theorem aeval_rel_three_eq_zero : aeval (solution_vector R) (rel r 3) = 0 := by
  have e : rel r 3 = X join_of_ring_hom_ranges.b - X join_of_ring_hom_ranges.weight_of_pair ^ r * X join_of_ring_hom_ranges.index_three := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, eval_b_eq, eval_beta_eq, eval_v_eq]
  linear_combination (-(R.μ : 𝓞 F)) * R.beta_r_times_V_b1_eq_M1_c_minus_a

theorem aeval_rel_four_eq_zero : aeval (solution_vector R) (rel r 4) = 0 := by
  have e : rel r 4 = X join_of_ring_hom_ranges.c - (X join_of_ring_hom_ranges.a + X join_of_ring_hom_ranges.b) := rfl
  rw [e]
  simp only [map_sub, map_add, aeval_X, eval_a_eq, eval_b_eq, eval_c_eq]
  ring

theorem aeval_rel_five_eq_zero : aeval (solution_vector R) (rel r 5) = 0 := by
  have e : rel r 5 = X join_of_ring_hom_ranges.m - (X join_of_ring_hom_ranges.s * X join_of_ring_hom_ranges.b + X join_of_ring_hom_ranges.t * X join_of_ring_hom_ranges.a) := rfl
  rw [e]
  simp only [map_sub, map_add, map_mul, aeval_X, eval_m_eq, eval_s_eq, eval_t_eq, eval_a_eq, eval_b_eq]
  linear_combination (R.μ : 𝓞 F) * R.mu_equals_M0_times_M1 - ((R.μ : 𝓞 F) * R.M₁) * R.derivation_mul_valuation_bound_valuation_quadratic_form_bounds

theorem aeval_rel_six_eq_zero : aeval (solution_vector R) (rel r 6) = 0 := by
  have e : rel r 6 = X join_of_ring_hom_ranges.teichmuller_product - modified_energy_functional r := rfl
  rw [e]
  simp only [map_sub, aeval_X, eval_phi_eq, aeval_eq_phi, sub_self]

end

theorem evaluation_vanishing_condition_holds : polynomial_relations_hold := by
  intro F _ _ r R i
  fin_cases i
  exacts [aeval_rel_zero_eq_zero R, aeval_rel_one_eq_zero R, aeval_rel_two_eq_zero R, aeval_rel_three_eq_zero R, aeval_rel_four_eq_zero R, aeval_rel_five_eq_zero R, aeval_rel_six_eq_zero R]

end bounded_height_framework.F
