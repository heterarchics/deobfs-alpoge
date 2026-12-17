import Proofs.family_reindex_expansion
import Proofs.bounded_height_growth_framework
import Proofs.base_case_lift_transfer
import Proofs.cell_measurable_ops
import Proofs.transference_struct
import Proofs.indexed_element_transference
import Proofs.graded_index_bound_transference
import Proofs.hilbert_nullstellensatz_core
import Proofs.graded_ideal_witt_constructions
import Proofs.schwarz_lemma_nullstellensatz
import Proofs.filtration_submodule_def
import Proofs.alg_hom_submodule_membership
import Proofs.parametric_integral_rename
import Proofs.graded_ideal_membership
import Proofs.witt_vector_filtration
import Proofs.witt_filtration_frobenius
import Proofs.scaled_monomial_transform
import Proofs.witt_vector_endomorphism
import Proofs.witt_vector_evaluation
import Proofs.witt_vector_variables
import Proofs.house_value_properties
import Proofs.house_function_bounds
import Proofs.algebraic_height_properties
import Proofs.monomial_degree_bounds
import Proofs.house_bound_embeddings
import Proofs.height_log_norm_identity
import Proofs.ideal_factor_multiplicity
import Proofs.log_height_subadditive
import Proofs.constant_shift_index
import Proofs.smooth_curve_polynomials
import Proofs.witt_vector_valuation_rename
import Proofs.witt_congruence_pair
import Proofs.pair_smooth_curve_def
import Proofs.valuation_measure_bounds
import Proofs.homogeneous_poly_involution
import Proofs.weight_bound_inductive_estimates
import Proofs.admissible_approximation_framework
import Proofs.parameter_size_bounds
import Proofs.inequality_chain_bound
import Proofs.sieve_inequality_chain
import Proofs.energy_zeta_bound
import Proofs.sieve_zeta_multiplicative
import Proofs.polynomial_inequality_chain
import Proofs.sieve_separation_bound
import Proofs.prime_interval_power_bound
import Proofs.opaque_prop_instance
import Proofs.power_bound_geometric_decay
import Proofs.monotone_bounded_height
import Proofs.hilbert_nullstellensatz_scale_factor

namespace bounded_height_framework.hilbert_nullstellensatz_core.field_structure_field_extension_transfer
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section powers
variable {a k s : ℕ}

theorem quartic_polynomial_inequality (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 +
      (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) := by ring
  omega

theorem exponential_bound_inequality_ideal_membership_bounds (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := quartic_polynomial_inequality k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem real_exponential_bound (hk : 1 ≤ k) (hs : s ≤ a) : growth_factor_expr k s s ≤
    ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) + (4 * a + 11)) := by
  have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * inverse_twelve_k_sq k) = 4 * (k : ℝ) ^ 4 := by unfold inverse_twelve_k_sq; field_simp; ring
  have hc : geometric_decay_term_power_sum_bounds k s 1 * inverse_twelve_k_sq k = 20 * (k : ℝ) ^ 2 * base_scale_factor k s := by unfold base_scale_factor; field_simp
  have q := quartic_polynomial_inequality k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
          (exponential_bound_inequality_ideal_membership_bounds hk hs)
  unfold growth_factor_expr
  rw [he, hc, formula_hilbert_nullstellensatz_core k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

end bounded_height_framework.hilbert_nullstellensatz_core.field_structure_field_extension_transfer
