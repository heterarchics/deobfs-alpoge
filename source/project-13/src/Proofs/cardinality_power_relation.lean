import Proofs.admissible_approximation_framework
import Proofs.iterated_power_growth_bound
import Proofs.bounded_height_growth_framework
import Proofs.base_case_lift_transfer
import Proofs.cell_measurable_ops
import Proofs.transference_struct
import Proofs.indexed_element_transference
import Proofs.graded_index_bound_transference
import Proofs.family_reindex_expansion
import Proofs.hilbert_nullstellensatz_core
import Proofs.graded_ideal_witt_constructions
import Proofs.schwarz_lemma_nullstellensatz
import Proofs.hilbert_nullstellensatz_scale_factor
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
import Proofs.witt_vector_frobenius_4
import Proofs.basis_index_decay_formula
import Proofs.witt_vector_weight_filtration_2
import Proofs.witt_vector_weight
import Proofs.witt_ideal_membership
import Proofs.finsupp_weight_frobenius
import Proofs.submodule_weight_bounds
import Proofs.diophantine_expression
import Proofs.tower_function_bounds

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.tower_data_probabilistic_independence_bounds
open E entropy_decomposition_determinant MvPolynomial
open E.diophantine_approximation_main_5

theorem cardinality_bounds_ramsey_complexity_bounds {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n)
    (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (index_type_v1 ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (index_type_v2 κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ scaled_k_pow8 k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have h_is_integral_5 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h_idempotent_5 : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have h_sq_le_sq_2 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have hs_mem : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have truncated_lemma_2 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [scaled_k_pow8, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end bounded_height_framework.tower_data_probabilistic_independence_bounds

end

end

namespace bounded_height_framework.tower_data_probabilistic_independence_bounds
open E height_bound_monomial_system E.hydra_growth_complexity_bounds

theorem power_relation_preservation {y c a b j : ℕ} (ha : equiv_structure 0 y c a) (hb : b ≤ 2 ^ j) :
    equiv_structure 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)

end bounded_height_framework.tower_data_probabilistic_independence_bounds
