import Proofs.iterate_bound_estimates
import Proofs.auxiliary_bound_composition

namespace bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation

open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.gaussian_theta_transformations

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : good_function_structure_probabilistic_independence_bounds H)
include h

theorem iterate_bound_shift (hx : x ≤ H^[n] b) :
    expr_g x ≤ H^[n + 5] b := by
  unfold expr_g
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.two_pow_q_le_C

theorem bound_single_op_13 {G : ℕ → ℕ} (hG : iterate_bound_prop_iterated_operation_bounds H b 13 G) (hx : x ≤ H^[n] b) :
    aux_degree_linear G x ≤ H^[n + 18] b := by
  unfold aux_degree_linear
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hG | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings
    | apply h.dual_scalar_mul_le

theorem bound_unary_op_6_2 (hx : x ≤ H^[n] b) :
    aux_bound_nwdl x ≤ H^[n + 6] b := by
  unfold aux_bound_nwdl
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le
    | apply h.two_pow_q_le_C

theorem bound_unary_op_7 (hx : x ≤ H^[n] b) :
    quadratic_bound_gaussian_theta_transformations x ≤ H^[n + 7] b := by
  unfold quadratic_bound_gaussian_theta_transformations
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

theorem bound_ternary_composite_145 {G₁ : ℕ → ℕ} (hG₁ : iterate_bound_prop_iterated_operation_bounds H b 10 G₁) {G₂ : ℕ → ℕ} (hG₂ : iterate_bound_prop_iterated_operation_bounds H b 10 G₂) {T : ℕ → ℕ}
    (hT : iterate_bound_prop_iterated_operation_bounds H b 21 T) (hx : x ≤ H^[n] b) :
    composite_bound_formula_gaussian_theta_transformations G₁ G₂ T x ≤ H^[n + 145] b := by
  unfold composite_bound_formula_gaussian_theta_transformations
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hG₁ | apply hG₂ | apply hT
    | apply bound_unary_op_6_2 h | apply bound_unary_op_7 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C

theorem bound_unary_op_6 (hx : x ≤ H^[n] b) :
    bound_2s_fourth x ≤ H^[n + 6] b := by
  unfold bound_2s_fourth
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le
    | apply h.two_pow_q_le_C

theorem bound_binary_op_12 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    bound_k_times_shifted x y ≤ H^[n + 12] b := by
  unfold bound_k_times_shifted
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply bound_unary_op_6 h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

theorem bound_binary_with_T_39 {T : ℕ → ℕ} (hT : iterate_bound_prop_iterated_operation_bounds H b 21 T) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    bound_T_k T x y ≤ H^[n + 39] b := by
  unfold bound_T_k
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hT
    | apply bound_binary_op_12 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

theorem bound_single_op_13_alt_34 {G : ℕ → ℕ} (hG : iterate_bound_prop_iterated_operation_bounds H b 13 G) (hx : x ≤ H^[n] b) :
    aux_degree_quadratic G x ≤ H^[n + 34] b := by
  unfold aux_degree_quadratic
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hG | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings
    | apply h.dual_scalar_mul_le

theorem bound_binary_op_29 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    bound_quadratic_k x y ≤ H^[n + 29] b := by
  unfold bound_quadratic_k
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply bound_unary_op_6 h
    | apply bound_binary_op_12 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

theorem bound_binary_with_T_C_109 {T : ℕ → ℕ} (hT : iterate_bound_prop_iterated_operation_bounds H b 21 T) {C : ℕ → ℕ} (hC : iterate_bound_prop_iterated_operation_bounds H b 37 C)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    bound_TC_k T C x y ≤ H^[n + 109] b := by
  unfold bound_TC_k
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hT | apply hC
    | apply bound_binary_op_29 h | apply bound_binary_op_12 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

theorem bound_unary_op_6_3 (hx : x ≤ H^[n] b) :
    expr_h_quadratic x ≤ H^[n + 6] b := by
  unfold expr_h_quadratic
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

theorem bound_unary_op_19 (hx : x ≤ H^[n] b) :
    expr_i x ≤ H^[n + 19] b := by
  unfold expr_i
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply bound_unary_op_6_3 h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

theorem bound_binary_op_27 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    expr_j x y ≤ H^[n + 27] b := by
  unfold expr_j
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply bound_unary_op_19 h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

theorem bound_unary_with_T_k1_180 {T : ℕ → ℕ → ℕ} (hT : binary_fun_bounded_by_iterate H b 51 T) {k₁ : ℕ → ℕ → ℕ} (hk₁ : binary_fun_bounded_by_iterate H b 121 k₁)
    (hx : x ≤ H^[n] b) :
    auxiliary_n_bound T k₁ x ≤ H^[n + 180] b := by
  unfold auxiliary_n_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hT | apply hk₁ | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings

theorem bound_binary_with_C0_T_k1_215 {C₀ : ℕ → ℕ} (hC₀ : iterate_bound_prop_iterated_operation_bounds H b 28 C₀) {T : ℕ → ℕ → ℕ} (hT : binary_fun_bounded_by_iterate H b 48 T)
    {k₁ : ℕ → ℕ → ℕ} (hk₁ : binary_fun_bounded_by_iterate H b 118 k₁) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxiliary_c_bound C₀ T k₁ x y ≤ H^[n + 215] b := by
  unfold auxiliary_c_bound
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hC₀
    | apply hT | apply hk₁ | apply bound_unary_with_T_k1_180 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

theorem bound_binary_six_params_846 {T : ℕ → ℕ → ℕ} (hT : binary_fun_bounded_by_iterate H b 45 T) {k₁ : ℕ → ℕ → ℕ} (hk₁ : binary_fun_bounded_by_iterate H b 115 k₁)
    {p₀ : ℕ → ℕ → ℕ} (hp₀ : binary_fun_bounded_by_iterate H b 6 p₀) {C₀ : ℕ → ℕ} (hC₀ : iterate_bound_prop_iterated_operation_bounds H b 25 C₀) {p₁ : ℕ → ℕ}
    (hp₁ : iterate_bound_prop_iterated_operation_bounds H b 6 p₁) {k' : ℕ → ℕ → ℕ} (hk' : binary_fun_bounded_by_iterate H b 33 k') (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxiliary_prime_bound T k₁ p₀ C₀ p₁ k' x y ≤ H^[n + 846] b := by
  unfold auxiliary_prime_bound
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hT
    | apply hk₁ | apply hp₀ | apply hC₀ | apply hp₁ | apply hk' | apply bound_unary_with_T_k1_180 h
    | apply bound_binary_with_C0_T_k1_215 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

theorem multi_arg_bound_865 {B : ℕ → ℕ} (hB : iterate_bound_prop_iterated_operation_bounds H b 13 B) {T : ℕ → ℕ → ℕ} (hT : binary_fun_bounded_by_iterate H b 42 T)
    {k₁ : ℕ → ℕ → ℕ} (hk₁ : binary_fun_bounded_by_iterate H b 112 k₁) {p₀ : ℕ → ℕ → ℕ} (hp₀ : binary_fun_bounded_by_iterate H b 3 p₀) {C₀ : ℕ → ℕ}
    (hC₀ : iterate_bound_prop_iterated_operation_bounds H b 22 C₀) {p₁ : ℕ → ℕ} (hp₁ : iterate_bound_prop_iterated_operation_bounds H b 3 p₁) {k' : ℕ → ℕ → ℕ} (hk' : binary_fun_bounded_by_iterate H b 30 k')
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxiliary_j_bound B T k₁ p₀ C₀ p₁ k' x y ≤ H^[n + 865] b := by
  unfold auxiliary_j_bound
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hB
    | apply hT | apply hk₁ | apply hp₀ | apply hC₀ | apply hp₁ | apply hk' | apply bound_binary_six_params_846 h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

theorem two_arg_bound_868 {B : ℕ → ℕ} (hB : iterate_bound_prop_iterated_operation_bounds H b 10 B) {G : ℕ → ℕ} (hG : iterate_bound_prop_iterated_operation_bounds H b 10 G)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    aux_bound_composition B G x y ≤ H^[n + 868] b := by
  unfold aux_bound_composition
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hB
    | apply hG | apply multi_arg_bound_865 h | apply bound_binary_with_T_39 h
    | apply bound_single_op_13 h | apply bound_binary_with_T_C_109 h | apply bound_single_op_13_alt_34 h
    | apply bound_unary_op_19 h | apply bound_binary_op_27 h

theorem two_arg_bound_1176 {tower_fixed_subgroup : ℕ → ℕ} (h_aeval_ne_zero : iterate_bound_prop_iterated_operation_bounds H b 148 tower_fixed_subgroup) {J₀ : ℕ → ℕ → ℕ} (hJ₀ : binary_fun_bounded_by_iterate H b 871 J₀)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    iterated_bound_formula tower_fixed_subgroup J₀ x y ≤ H^[n + 1176] b := by
  unfold iterated_bound_formula
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h_aeval_ne_zero | apply hJ₀ | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings
    | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C

theorem four_arg_bound_1179 {B : ℕ → ℕ} (hB : iterate_bound_prop_iterated_operation_bounds H b 7 B) {G : ℕ → ℕ} (hG : iterate_bound_prop_iterated_operation_bounds H b 7 G)
    {G₁ : ℕ → ℕ} (hG₁ : iterate_bound_prop_iterated_operation_bounds H b 7 G₁) {G₂ : ℕ → ℕ} (hG₂ : iterate_bound_prop_iterated_operation_bounds H b 7 G₂) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    aux_bound_combined B G G₁ G₂ x y ≤ H^[n + 1179] b := by
  unfold aux_bound_combined
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | apply hB | apply hG | apply hG₁ | apply hG₂
    | apply two_arg_bound_1176 h | apply bound_ternary_composite_145 h | apply bound_single_op_13 h
    | apply two_arg_bound_868 h

theorem three_arg_bound_140 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    auxiliary_bound_function_gaussian_theta_transformations x y z ≤ H^[n + 140] b := by
  have step : ∀ c, exponential_bound_u c ≤ H^[6] c := fun c => by
    have hc : c ≤ H^[0] c := le_rfl
    unfold exponential_bound_u
    repeat' with_reducible first
      | exact h.up hc (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le
      | apply h.two_pow_q_le_C
  refine h.up (h.iterate_bound_accumulation 6 (i := n + 5) (n := 20) (x := fun j => exponential_bound_u^[j] (x + y + z + 2)) ?_ fun j _ => ?_)
    (by omega)
  · exact h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.up (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings hx hy) (h.up hz (by omega))) (by omega))
      (iterate_ge_thousand h (by decide) (by omega))
  · rw [Function.iterate_succ_apply']
    exact step _

theorem five_arg_bound_31 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (boolean_component_weight : v ≤ H^[n] b) :
    degree_bound_formula_gaussian_theta_transformations_2 x y z u v ≤ H^[n + 31] b := by
  unfold degree_bound_formula_gaussian_theta_transformations_2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

theorem two_arg_bound_36 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    expr_k_with_opaque_g x y ≤ H^[n + 36] b := by
  unfold expr_k_with_opaque_g
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply five_arg_bound_31 h
    | apply h.dual_scalar_mul_le

end bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation
