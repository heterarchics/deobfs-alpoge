module
public import Proofs.cone_eval_mod_p
public import Proofs.admissible_valuation_limit
public import Proofs.frobenius_twist_construction
public import Proofs.gamma_bound_majorant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}

def option_int_type.def_height_bounds_and_constructions_3 (p : ℕ) [Fact p.Prime] (v : option_int_type) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) := onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (option_int_type.mk_word p v)

structure height_bound_structure_cone_evaluation_bounds_3 (n : ℕ) (U : Set ℝ) (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) (v₀ : ℤ)
    (c : Fin (r + 1) → ℕ → ℝ≥0) (η : linear_recurrence_and_polynomial_bounds p W.M) : Prop where
  property_2 : η.martingale_integrable
  fix : ∀ s, stabilizer_of_coloring Z (η.support_pair s)
  pos : ∀ u : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) η
  neg : ∀ B : partition_block, -cone_self_pairing_sum p n (scalar_multiple_of_set_sequence c U) ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (B.tag_negate W)) η
  sq_norm_eq_integral_sq : norm_from_origin η ^ 2 = cone_pairing_sum p n (scalar_multiple_of_set_sequence c U) (scalar_multiple_of_set_sequence c U)
  con : ∀ y, antitone_finitely_supported n y → approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence y U) →
    cone_pairing_sum p n (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (option_int_type.def_height_bounds_and_constructions_3 p (some v₀)) (cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v₀) η
  fib : approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence c U) → η.support_pair (option_int_type.def_height_bounds_and_constructions_3 p (some v₀)) = cone_with_integer_shift S n (scalar_multiple_of_set_sequence c U) Z v₀
  dg : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence c U) → η.sup_value ≤ weighted_cone_sum_cone_evaluation_bounds_3 p n (scalar_multiple_of_set_sequence c U)
  modulus_growth : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence c U) → ∀ x : ℝ≥0, x ≤ 1 →
    x * cone_pairing_sum p n (decreasing_scalar_cone_sequence r n (combined_subspace U)) (scalar_multiple_of_set_sequence c U) ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (x • cone_reversed_coefficients S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) Z) η
  eval_bound_eq : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence c U) → ∀ y, antitone_finitely_supported n y → modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence y U) → approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence y U) →
    cone_pairing_sum p n (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) η
  gen : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence c U) → ∀ y, antitone_finitely_supported n y → modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence y U) → ∀ v : option_int_type,
    inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (cone_family_by_option_int S n (scalar_multiple_of_set_sequence y U) Z v)) η = cone_pairing_sum_reversed p n (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U)
  cone_evaluation_bound_2 : nondecreasing_with_shifted_j p (scalar_multiple_of_set_sequence c U) → ∀ v : option_int_type, η.support_pair (option_int_type.def_height_bounds_and_constructions_3 p v) = cone_family_by_option_int S n (scalar_multiple_of_set_sequence c U) Z v
  approximate_nondecreasing_prop : nondecreasing_with_shifted_j p (scalar_multiple_of_set_sequence c U) → ∀ (v : ℤ) y, antitone_finitely_supported n y → approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence y U) →
    cone_pairing_sum p n (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (option_int_type.def_height_bounds_and_constructions_3 p (some v)) (cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v) η

end spectral_character_approximation.cone_evaluation_bounds
