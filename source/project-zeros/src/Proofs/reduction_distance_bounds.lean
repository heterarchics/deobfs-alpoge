module

public import Proofs.automorphism_energy
public import Proofs.cone_approximation_sieve
public import Proofs.reduction_map_error_bounds
public import Proofs.pairwise_height_lower_bound
public import Proofs.pairing_divisor_approximation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

theorem resultant_difference_bound {m q : ℕ} [NeZero q] {a a' : bounded_measurable_function L} (hc : 1 ≤ c) (norm_inv_two_complex_le_one : 2 ≤ c) (ha : chain_and_tails_property w sc c B m a)
    (ha' : chain_and_tails_property w sc c B m a') (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    |inner_product_form (R.sieve_map_definition a q X) (R.sieve_map_definition a' q X) - automorphism_family_distance m a a'| ≤ sc.e * sc.T ^ 2 := by
  apply cone_approximation_bounds_3.resultant_difference_bound R <;> assumption

theorem norm_sq_bound_single {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (norm_inv_two_complex_le_one : 2 ≤ c) (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q)
    {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) : norm_from_origin (R.sieve_map_definition a q X) ^ 2 ≤ 2 * Fintype.card w.D * sc.T := by
  apply cone_approximation_bounds_3.norm_sq_bound_single R <;> assumption

theorem dist_xi_zeta_bound {m q : ℕ} [NeZero q] {a a' : bounded_measurable_function L} (hc : 1 ≤ c) (norm_inv_two_complex_le_one : 2 ≤ c) (ha : chain_and_tails_property w sc c B m a) (ha' : chain_and_tails_property w sc c B m a')
    (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    dist (R.sieve_map_definition a q X) (R.sieve_map_definition a' q X) ^ 2 ≤ energy_form m a a' + sc.e * sc.T ^ 2 := by
  apply cone_approximation_bounds_3.dist_xi_zeta_bound R <;> assumption

theorem dist_bound_two_elements {m q : ℕ} [NeZero q] {a a' : bounded_measurable_function L} (hc : 1 ≤ c) (norm_inv_two_complex_le_one : 2 ≤ c) (ha : chain_and_tails_property w sc c B m a) (ha' : chain_and_tails_property w sc c B m a')
    (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    dist (R.sieve_map_definition a q X) (R.sieve_map_definition a' q X) ≤ √(energy_form m a a') + sc.e * sc.T ^ 2 := by
  apply cone_approximation_bounds_3.dist_bound_two_elements R <;> assumption

theorem dist_additivity_bound {m q : ℕ} [NeZero q] {a a' : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (ha' : chain_and_tails_property w sc c B m a')
    (h_idempotent_9 : chain_and_tails_property w sc c B m (a + a')) (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    dist (R.sieve_map_definition (a + a') q X) (R.sieve_map_definition a q X ⊞₂ R.sieve_map_definition a' q X) ≤ sc.e * sc.T ^ 2 := by
  apply reduction_map_error_bounds.dist_additivity_bound R <;> assumption

theorem dist_scalar_mult_bound {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a)
    (h_param_4 : chain_and_tails_property w sc c B m (κ • a)) (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    dist (R.sieve_map_definition (κ • a) q X) (κ • R.sieve_map_definition a q X) ≤ sc.e * sc.T ^ 2 := by
  apply reduction_map_error_bounds.dist_scalar_mult_bound R <;> assumption

theorem dist_summation_bound {ν : Type} [Fintype ν] {m q : ℕ} [NeZero q] {a : ν → bounded_measurable_function L}
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, chain_and_tails_property w sc c B m (a i)) (hs : chain_and_tails_property w sc c B m (∑ i, a i))
    (valuation_bound_estimate_discriminant_solution_decomposition : ∀ s : Finset ν, chain_and_tails_property w sc c B m (∑ i ∈ s, a i))
    (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    dist (R.sieve_map_definition (∑ i, a i) q X) (span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a i) q X) ≤ sc.e * sc.T ^ 2 := by
  apply reduction_map_error_bounds.dist_summation_bound R <;> assumption

theorem pairwise_height_lower_bound {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a)
    (ha' : chain_and_tails_property w sc c B m' a') (hq : is_admissible_packing w sc m q) (hq' : is_admissible_packing w sc m' q') {X : product_finite_type → vec_mod_q w.D q}
    {X' : product_finite_type → vec_mod_q w.D q'} (hX : uniform_random_variable X) (hX' : uniform_random_variable X') :
    -(sc.e * sc.T ^ 2) ≤ inner_product_form (R.sieve_map_definition a q X) (R.sieve_map_definition a' q' X') := by
  apply height_and_inner_product_lower_bounds.pairwise_height_lower_bound R <;> assumption

theorem lower_bound_y_x_z {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q)
    {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) {Δ : Type} [Fintype Δ] {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hH : H Z ≤ sc.T ^ 2) :
    -(sc.e * sc.T ^ 2) ≤ inner_product_form (R.sieve_map_definition a q X) (kernel_quotient_path_construction w.W Z) := by
  apply height_and_inner_product_lower_bounds.lower_bound_y_x_z R <;> assumption

theorem bilinear_form_approximation_2 {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (norm_inv_two_complex_le_one : 2 ≤ c) (ha : chain_and_tails_property w sc c B m a)
    (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    |inner_product_form (R.sieve_map_definition a q X) (kernel_quotient_path_construction w.W X) - automorphism_family_weight m a| ≤ sc.e * sc.T ^ 2 := by
  apply pairing_divisor_approximation_2.bilinear_form_approximation_2 R <;> assumption

theorem lower_bound_y_x_b {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q)
    {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) (matrix_block_diagonal_support : partition_block) (hB : norm_from_origin (matrix_block_diagonal_support.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -automorphism_family_weight m a - sc.e * sc.T ^ 2 ≤ inner_product_form (R.sieve_map_definition a q X) (matrix_block_diagonal_support.tag_negate w.W) := by
  apply height_and_inner_product_lower_bounds.lower_bound_y_x_b R <;> assumption

theorem pairing_divisor_approximation {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q)
    {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) {Ω v : ℕ} (h_mem_omega_2 : q = Ω * v) (sym_implies : is_admissible_packing w sc m Ω) :
    inner_product_form (R.sieve_map_definition a q X) (kernel_quotient_path_construction w.W fun o => quotient_by_omega Ω (X o)) ≤ sc.e * sc.T ^ 2 := by
  apply pairing_divisor_approximation_2.pairing_divisor_approximation R <;> assumption

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation
