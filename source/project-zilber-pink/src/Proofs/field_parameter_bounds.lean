module
public import Proofs.interpolation_swap_structure
public import Proofs.frobenius_ideal_structure
public import Proofs.projection_module_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_parameter_bounds_and_existence

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem field_parameter_bounds (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) :
    sc.T ^ c ≤ (K.Γ : ℝ) ∧ 1 ≤ prime_power_exponent p ∧ prime_power_exponent p ≤ r_val ∧ 2 * prime_power_exponent p ≤ (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p := by
  have sieve_card_bound := K.jacobian_u_bound_exp
  have h_continuous_4 : sc.T ^ c ≤ g.β := sieve_card_bound.1.2.2.2.1
  have h_hundred_le : (1 : ℝ) ≤ r_val := by linarith [K.h_lower_bound_17]
  have hT : (1 : ℝ) ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ h_hundred_le
  have hβ : (1 : ℝ) ≤ g.β := (one_le_pow₀ hT).trans h_continuous_4
  have beta_in_t : (1 : ℝ) ≤ g.β * r_val := one_le_mul_of_one_le_of_one_le hβ h_hundred_le
  have h1 : g.β ≤ g.β * r_val := le_mul_of_one_le_right (by linarith) h_hundred_le
  have h2 : g.β * r_val ≤ (g.β * r_val) ^ 3 := le_self_pow₀ beta_in_t (by norm_num)
  have hP2 : (2 : ℝ) ≤ (prime_ideal_degree p : ℝ) := by exact_mod_cast p.1.P.2.two_le
  have hP1 : (1 : ℝ) ≤ (prime_ideal_degree p : ℝ) := by linarith
  obtain ⟨-, hf1, hfd⟩ := absNorm_equals_prime_pow_degree p
  have main_hypothesis : 1 ≤ prime_ideal_conductor p := hf1
  have h_fderiv_eq_3 : prime_ideal_conductor p ≤ Fintype.card w.D := by rw [main_construction_data_additive_combinatorics_sieve.card_D_eq_finrank]; exact hfd
  have hQf : prime_power_exponent p ≤ (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p := pow_le_pow_right₀ hP1 (Nat.sub_le _ _)
  have nat_degree_eq_d : (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p ≤ (prime_ideal_degree p : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 h_fderiv_eq_3
  refine ⟨h_continuous_4.trans (h1.trans (h2.trans K.cubic_bound_8)), one_le_pow₀ hP1, hQf.trans (nat_degree_eq_d.trans K.valuation_nonneg_pow_valuation_int_part_algebraic_laws), ?_⟩
  have hsplit : (prime_ideal_degree p : ℝ) ^ prime_ideal_conductor p = prime_power_exponent p * (prime_ideal_degree p : ℝ) := by
    unfold prime_power_exponent
    rw [← pow_succ, Nat.sub_add_cancel main_hypothesis]
  rw [hsplit, mul_comm]
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ prime_power_exponent p := by linarith [one_le_pow₀ (n := prime_ideal_conductor p - 1) hP1, show prime_power_exponent p = (prime_ideal_degree p : ℝ) ^ (prime_ideal_conductor p - 1) from rfl]
  exact mul_le_mul_of_nonneg_left hP2 h_log_height_nonneg_2

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_parameter_bounds_and_existence
