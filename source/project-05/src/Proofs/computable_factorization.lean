import Proofs.weighted_homogeneous_vanishing
import Proofs.meromorphic_quadratic_forms
import Proofs.theta_series_derivative
import Proofs.log_height_product_bound

open multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms

open elimination_height_bounds multivariable_power_series_bounds

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

private theorem nonzero_matrix_quadratic_forms_2 (g : ℕ) : def_factorial_power_bound g ≠ 0 := by
  unfold def_factorial_power_bound
  positivity

theorem base_value_divisible_by_eight (g : ℕ) : 8 ∣ def_factorial_power_bound g :=
  Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _

theorem enumeration_ne_zero (e : ℕ → ℕ) (g : ℕ) : factorial_bound_product e g ≠ 0 :=
  mul_ne_zero (nonzero_matrix_quadratic_forms_2 g) (Nat.factorial_ne_zero _)

theorem computable_factorization_exists (h : growth_valuation_discriminant_bounds e C) {g M : ℕ} (hM : M ≠ 0) (hd : factorial_bound_product e g ∣ M) :
    log_height_bound_matrix_quadratic_forms_4 g M (composite_bound_matrix_quadratic_forms e C g M) :=
  main_bound_theorem_matrix_quadratic_forms h symmetric_matrix_vanishing_condition_holds height_preserving_approximation_holds weighted_homogeneous_nonvanishing_instance
    (main_result_matrix_quadratic_forms_7 symmetric_matrix_vanishing_condition_holds height_preserving_approximation_holds weighted_homogeneous_nonvanishing_instance)
    (even_iff_two_dvd.2 ((show 2 ∣ 8 by norm_num).trans (base_value_divisible_by_eight g)))
    ((lattice_set_is_countable g).holds_matrix_quadratic_forms_4 theta_function_multiplicative_recurrence reduction_implies_equivalence_holds (nonzero_matrix_quadratic_forms_2 g)) hM hd
    ((lattice_set_is_countable g).divisibility_congruence_result theta_function_multiplicative_recurrence reduction_implies_equivalence_holds theta_series_nonvanishing_entry theta_function_polynomial_bound_matrix_quadratic_forms_3 theta_modular_invariance_main (by
      positivity) hM
      ((show 4 ∣ 8 by norm_num).trans (base_value_divisible_by_eight g)) ((dvd_mul_right _ _).trans hd))

theorem computable_enumeration_of_set_matrix_quadratic_forms (h : growth_valuation_discriminant_bounds e C) : height_bound_family (factorial_bound_product e) (specialized_composite_bound e C) :=
  fun g =>
  ⟨enumeration_ne_zero e g, (base_value_divisible_by_eight g).mul_right _,
    computable_factorization_exists h (enumeration_ne_zero e g) dvd_rfl⟩

private theorem computable_pair_conjunction :
    Computable def_factorial_power_bound ∧ Computable fun g => auxiliary_bound_g_N g (def_factorial_power_bound g) :=
  have h : Computable def_factorial_power_bound := by
    unfold def_factorial_power_bound
    fun_prop
  ⟨h, auxiliary_bound_g_N_computable.comp .id h⟩

theorem computable_of_computable_enum (he : Computable e) : Computable (bound_composed_g e) := by
  have h := (schmidt_evertse_ferretti_toolkit.computable_bound_matrix_quadratic_forms he).comp
    ((computability_of_auxiliary_functions_matrix_quadratic_forms auxiliary_bound_g_N_computable).2.comp
      (Computable.id.pair computable_pair_conjunction.1))
  unfold bound_composed_g
  simpa only [id] using h

theorem computable_divisor_function (he : Computable e) : Computable (factorial_bound_product e) := by
  have ⟨h₁, h₂⟩ := computable_pair_conjunction
  have h₃ := (computability_of_auxiliary_functions_matrix_quadratic_forms auxiliary_bound_g_N_computable).1.comp (Computable.id.pair h₁)
  have h := computable_function_closure_alt.computable_mul_computable_function_closure_alt h₁ (computable_function_closure_alt.computable_factorial_computable_function_closure_alt
    (computable_function_closure_alt.computable_add_computable_function_closure_alt (computable_function_closure_alt.computable_add_computable_function_closure_alt (computable_of_computable_enum he)
    (computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt h₃
      (computable_function_closure_alt.computable_pow_computable_function_closure_alt h₁ (computable_function_closure_alt.computable_mul_computable_function_closure_alt (.const 2) .id))) h₂))
      h₂))
  unfold factorial_bound_product bound_with_enumeration_k_g_N
  simpa only [id, bound_composed_g] using h

theorem computable_binary_function_from_enum (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (specialized_composite_bound e C) := by
  have h₁ : Computable fun x : ℕ × ℕ => bound_composed_g e x.1 := (computable_of_computable_enum he).comp .fst
  have h₂ : Computable fun g =>
    auxiliary_height_coefficient (bound_expression_g_M_R g (factorial_bound_product e g) (4 * (g + 1).factorial)) :=
    auxiliary_height_coefficient_computable.comp (computable_composition_matrix_quadratic_forms_2 .id (computable_divisor_function he) (by fun_prop))
  exact computable_function_closure_alt.computable_add_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt
    (computable_function_closure_alt.computable_mul_computable_function_closure_alt h₁ (computable_function_closure_alt.computable_add_computable_function_closure_alt (h₂.comp .fst)
    (.const 1))) .snd)
    (computable_function_closure_alt.computable_list_sum_computable_function_closure_alt (computable_function_closure_alt.computable_list_map_computable_function_closure_alt
      (computable_function_closure_alt.computable_list_range_computable_function_closure_alt h₁) (h := fun x n =>
      C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end matrix_quadratic_forms
