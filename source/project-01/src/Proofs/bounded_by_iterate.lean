import Proofs.iterated_power_tower
import Proofs.siegel_theta_reduction

set_option autoImplicit false

namespace approximation_growth_bounds.G
open matrix_quadratic_form_bounds.N bounded_height_framework_2.gaussian_theta_transformations bounded_height_framework_2.gaussian_theta_transformations.additive_pair_structure

theorem Le_div_right {j R a b : ℕ} (h : Le j R a) : Le j R (a / b) := Le.Le_antitone (Nat.div_le_self _ _) h

def compatible_norm_map_structure (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ n R, growth_param_conditions R → n ≤ R → f n ≤ iterated_power_tower_bounded_height_finiteness c R

theorem compatible_norm_map_structure.subexponential_growth_iterate {c : ℕ} {f : ℕ → ℕ} (h : compatible_norm_map_structure c f) (k : ℕ) : compatible_norm_map_structure (k * c) f^[k] := fun n R hR hn => by
  induction k with
  | zero => rw [zero_mul]; exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply', add_mul, one_mul, add_comm, ← iterate_add_approximation_growth_bounds]
    exact h _ _ (hR.iterated_power_tower_bounded_height_finiteness _) ih

theorem compatible_norm_map_structure.up {c : ℕ} {f : ℕ → ℕ} (h : compatible_norm_map_structure c f) {n k R : ℕ} (hR : growth_param_conditions R) (hn : n ≤ E k R) (hc : c ≤ E k R) :
    f n ≤ E (k + 1) R := (h n _ (hR.E k) hn).trans (iterate_monotone_approximation_growth_bounds hc _)

theorem bounded_by_iterate_99_explicit_growth : compatible_norm_map_structure 99 iterated_growth_bounds.lift_to_extended_index := fun n R hR hn => by
  have e : ∀ x, diophantine_approximation_height_bounds.is_scalar_tower_map 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
  refine (?_ : Le 99 R _) hR
  rw [iterated_growth_bounds.lift_to_extended_index, e]
  repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default

theorem bounded_by_iterate_99_nested_size : compatible_norm_map_structure (99 * (99 * (99 * 99))) iterated_growth_bounds.size := by
  rw [iterated_growth_bounds.size]
  exact ((bounded_by_iterate_99_explicit_growth.subexponential_growth_iterate 99).subexponential_growth_iterate 99).subexponential_growth_iterate 99

theorem compatible_norm_map_structure.hensel_derivative_val_one_factorization {c : ℕ} {f : ℕ → ℕ} (h : compatible_norm_map_structure c f) : compatible_norm_map_structure (99 + c) (schmidt_evertse_ferretti_toolkit.hensel_derivative_val_one_factorization f) := fun n R hR hn => by
  have h1 := h n R hR hn
  have h2 := hn.trans (iterate_ge_self_approximation_growth_bounds c R)
  rw [← iterate_add_approximation_growth_bounds]
  refine (?_ : Le 99 (iterated_power_tower_bounded_height_finiteness c R) _) (hR.iterated_power_tower_bounded_height_finiteness c)
  rw [schmidt_evertse_ferretti_toolkit.hensel_derivative_val_one_factorization]
  repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default

variable {R g M n : ℕ}

theorem eight_times_le_E1 (hR : growth_param_conditions R) (hg : g ≤ R) : 8 * subgroup_map g ≤ E 1 R := le_one_of_le_enum hR (by
  unfold subgroup_map
  repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default)

theorem product_bound_le_E1 (hR : growth_param_conditions R) (hg : g ≤ R) (hr : subgroup_map g ≤ R) (hn : n ≤ R) : product_bound_gn g n * composite_bound_g_siegel_theta_bound g ≤ E 1 R := le_one_of_le_enum hR (by
  unfold product_bound_gn composite_bound_g_siegel_theta_bound tower_bound_implies_x_le_J height_lower_approx auxiliary_bound_g_squared auxiliary_bound_gn auxiliary_bound_n
  repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default)

theorem le_E1_ackermann_growth_bounds_3_2 (hR : growth_param_conditions R) (hg : g ≤ R) (hn : n ≤ R) : decode_list_nat g n ≤ E 1 R := le_one_of_le_enum hR (by
  unfold decode_list_nat
  repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default)

theorem le_E1_ackermann_growth_bounds_3_3 (hR : growth_param_conditions R) (hg : g ≤ R) : n_aux_definition g ≤ E 1 R := le_one_of_le_enum hR (by
  unfold n_aux_definition dual_property_6 discriminant_bound_gaussian_theta_transformations_3 factorial_bound_gaussian_theta_transformations bound_expression triangular_number_gaussian_theta_transformations
  repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default)

theorem seven_arg_bound_le_E2 {k H e C δ : ℕ} (hR : growth_param_conditions R) (hg : g ≤ R) (hM : M ≤ R) (hk : k ≤ R) (hH : H ≤ R) (he : e ≤ R)
    (hC : C ≤ R) (hδ : δ ≤ R) : aux_sum_bound g M k H e C δ ≤ E 2 R := by
  have h0 : normalized_eval_ratio g ≤ E 1 R := le_one_of_le_enum hR (by
    unfold normalized_eval_ratio
    repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default)
  have h1 : exponential_base g M (normalized_eval_ratio g + 2) k C ≤ E 1 R := le_one_of_le_enum hR (by
    unfold exponential_base factorial_power_bound_frame_existence_vanishing_bounds_2 normalized_eval_ratio
    repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default)
  have h2 := T_lower_bound_via_x 1 hk
  have h3 := T_lower_bound_via_x 1 hH
  have h4 := T_lower_bound_via_x 1 he
  have h5 := T_lower_bound_via_x 1 hC
  have reduction_coordinate_height_dichotomy := T_lower_bound_via_x 1 hδ
  refine hensel_derivative_val_one_factorization (k := 1) hR ?_
  unfold aux_sum_bound aux_product_bound tower_bound_frame_existence_vanishing_bounds exponent_count_frame_existence_vanishing_bounds
  repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default

theorem rel_le_E4 (hR : growth_param_conditions R) (hg : g ≤ R) (hM : M ≤ R) : rel g M ≤ E 4 R := by
  have k : ∀ {g k H e C δ : ℕ}, Le 99 R g → Le 99 R k → Le 99 R H → Le 99 R e → Le 99 R C → Le 99 R δ →
      aux_sum_bound g M k H e C δ ≤ E 3 R := fun a b c d e f => E_add_cancel 2 1 R ▸ seven_arg_bound_le_E2 (hR.E 1) (le_one_of_le_enum hR a) (T_lower_bound_via_x 1 hM)
        (le_one_of_le_enum hR b) (le_one_of_le_enum hR c) (le_one_of_le_enum hR d) (le_one_of_le_enum hR e) (le_one_of_le_enum hR f)
  have h1 : aux_sum_bound g M 1 (2 ^ g) 0 (max 1 (explicit_height_constant_gaussian_theta_transformations g M)) 1 ≤ E 3 R := by
    unfold explicit_height_constant_gaussian_theta_transformations bound_expression
    apply k
    repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default
  have h2 : aux_sum_bound g M (exponent_factor_b g) (factorial_power_bound_b g) (exponent_factor_c g) (max 1 (explicit_height_constant_gaussian_theta_transformations g M)) (M ^ (2 * normalized_eval_ratio g)) ≤
      E 3 R := by
    unfold explicit_height_constant_gaussian_theta_transformations bound_expression factorial_power_bound_b exponent_factor_c exponent_factor_b normalized_eval_ratio
    apply k
    repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default
  have h3 : aux_sum_bound g M (g + 2) (factorial_power_bound_frame_existence_vanishing_bounds_3 g) (exponent_factor_a g) (max 1 (explicit_height_constant_gaussian_theta_transformations g M)) (M ^ g) ≤ E 3 R := by
    unfold explicit_height_constant_gaussian_theta_transformations bound_expression factorial_power_bound_frame_existence_vanishing_bounds_3 exponent_factor_a normalized_eval_ratio
    apply k
    repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default
  have h4 : aux_sum_bound (g + 1) M 1 (2 ^ (g + 1)) 0 (max 1 (explicit_height_constant_gaussian_theta_transformations (g + 1) M)) 1 ≤ E 3 R := by
    unfold explicit_height_constant_gaussian_theta_transformations bound_expression
    apply k
    repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default
  have h5 := T_lower_bound_via_x 3 hM
  refine hensel_derivative_val_one_factorization (k := 3) hR ?_
  unfold rel iterate_Q
  repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default

section
open matrix_quadratic_forms_2
variable {c : ℕ} {G : ℕ → ℕ}

theorem and_composite_le_E1 (hR : growth_param_conditions R) (hg : g ≤ R) : def_factorial_power_bound g ≤ E 1 R ∧ tower_degree_bound_matrix_quadratic_forms g (def_factorial_power_bound g) ≤ E 1 R := by
  refine ⟨le_one_of_le_enum hR ?_, le_one_of_le_enum hR ?_⟩
  · unfold def_factorial_power_bound
    repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default
  · unfold tower_degree_bound_matrix_quadratic_forms tower_exponent_bound_matrix_quadratic_forms def_factorial_power_bound
    repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default

theorem le_E3 (h : compatible_norm_map_structure c G) (hR : growth_param_conditions R) (hg : g ≤ R) (hc : c ≤ E 1 R) : step_family G g ≤ E 3 R := by
  obtain ⟨h1, h2⟩ := and_composite_le_E1 hR hg
  have h3 := T_lower_bound_via_x 1 hg
  refine (h.hensel_derivative_val_one_factorization.subexponential_growth_iterate _).up (k := 2) hR (hensel_derivative_val_one_factorization (k := 1) hR ?_) (hensel_derivative_val_one_factorization (k := 1) hR ?_) <;>
    unfold matrix_quadratic_forms_2.size power_two_le_n base_count_bound
  all_goals repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default

theorem le_E4 (h : compatible_norm_map_structure c G) (hR : growth_param_conditions R) (hg : g ≤ R) (hc : c ≤ E 1 R) : N_factorial_bound G g ≤ E 4 R := by
  have h1 := up (k := 3) (and_composite_le_E1 hR hg).1
  have h2 := up (k := 3) (and_composite_le_E1 hR hg).2
  have h3 := T_lower_bound_via_x 3 hg
  have h4 := le_E3 h hR hg hc
  refine hensel_derivative_val_one_factorization (k := 3) hR ?_
  unfold N_factorial_bound intermediate_bound
  rw [← step_family]
  unfold power_two_le_n base_count_bound
  repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default

theorem c_bound (h : compatible_norm_map_structure c G) (hR : growth_param_conditions R) (hg : g ≤ R) (hM : M ≤ R) (hc : c ≤ E 1 R) :
    N_combined_bound G g M ≤ E 6 R ∧ N_sum_bound G g ≤ E 6 R := by
  have h0 := le_E3 h hR hg hc
  have h1 : ∑ n ∈ Finset.range (step_family G g), G n ≤ E 5 R := hensel_derivative_val_one_factorization (k := 4) hR (Le.G_sum
    (Le.le_of_le_R (by rw [Finset.card_range]; exact up h0))
    fun n hn => Le.le_of_le_R (h.up hR ((Finset.mem_range.1 hn).le.trans h0) (up hc)))
  have h2 : auxiliary_total_count g M (4 * (g + 1).factorial) ≤ E 5 R := up (j := 1) (le_one_of_le_enum hR (by
    unfold auxiliary_total_count exponential_bound_parameter aux_bound_g aux_power_bound_g_M_R linear_times_four_times_four_pow_g_plus_one four_times_four_pow_g
    repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default))
  have h3 := up (k := 5) h0
  refine ⟨hensel_derivative_val_one_factorization (k := 5) hR ?_, hensel_derivative_val_one_factorization (k := 5) hR ?_⟩
  · unfold N_combined_bound multivariable_power_series_bounds.auxiliary_height_coefficient multivariable_power_series_bounds.witt_poly_degree_bound_witt_vector_height_bounds_3_3 multivariable_power_series_bounds.iterated_complexity_bound multivariable_power_series_bounds.complexity_bound_B
    repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default
  · unfold N_sum_bound
    repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default

end

theorem constant_99_pow4_le_E1 (hR : growth_param_conditions R) : 99 * (99 * (99 * 99)) ≤ E 1 R :=
  le_one_of_le_enum hR (Le.mul Le.le_of_le_default (Le.mul Le.le_of_le_default (Le.mul Le.le_of_le_default Le.le_of_le_default)))

theorem low_le_K (hR : growth_param_conditions R) (hg : g ≤ R) (hM : M ≤ R) : iterated_power_tower_bounded_height_finiteness 3 (g + 8) ≤ E 1 R ∧ M ^ (2 * g) ≤ E 1 R := by
  rw [show iterated_power_tower_bounded_height_finiteness 3 (g + 8) = 2 ^ 2 ^ 2 ^ (g + 8) from rfl]
  refine ⟨le_one_of_le_enum hR ?_, le_one_of_le_enum hR ?_⟩
  all_goals repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.le_of_le_default

end approximation_growth_bounds.G
