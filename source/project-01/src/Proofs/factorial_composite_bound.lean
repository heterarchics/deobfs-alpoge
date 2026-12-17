import Proofs.height_bound_quadratic_forms_4
import Proofs.tower_degree_vanishing
import Proofs.divisibility_height_bound_2
import Proofs.weighted_homogeneous_eval_4
import Proofs.theta_series_deformation
import Proofs.gaussian_sum_height_bound

namespace matrix_quadratic_forms_2

open elimination_height_bounds multivariable_power_series_bounds

def factorial_bound_product (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  def_factorial_power_bound g * (intermediate_bound e (tower_degree_bound_matrix_quadratic_forms g (def_factorial_power_bound g)) g (def_factorial_power_bound g)).factorial

def size_based_bound (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  schmidt_evertse_ferretti_toolkit.bound e (size (tower_degree_bound_matrix_quadratic_forms g (def_factorial_power_bound g)) g (def_factorial_power_bound g))

def composite_bound_matrix_quadratic_forms (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g M d : ℕ) : ℕ :=
  size_based_bound e g * (auxiliary_height_coefficient (auxiliary_total_count g M (4 * (g + 1).factorial)) + 1) * d +
    ∑ n ∈ Finset.range (size_based_bound e g), C n d

def specialized_composite_bound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := composite_bound_matrix_quadratic_forms e C g (factorial_bound_product e g) d

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem base_value_nonzero (g : ℕ) : def_factorial_power_bound g ≠ 0 := by
  unfold def_factorial_power_bound
  positivity

theorem base_value_divisible_by_eight (g : ℕ) : 8 ∣ def_factorial_power_bound g :=
  Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _

theorem enumeration_ne_zero (e : ℕ → ℕ) (g : ℕ) : factorial_bound_product e g ≠ 0 :=
  mul_ne_zero (base_value_nonzero g) (Nat.factorial_ne_zero _)

theorem divisor_witness_exists (h : determinant_height_bound_statement e C) {g M : ℕ} (hM : M ≠ 0) (hd : factorial_bound_product e g ∣ M) :
    height_bound_property_matrix_quadratic_forms_2 g M (composite_bound_matrix_quadratic_forms e C g M) :=
  divisibility_bound_with_sum h main_theorem_39 height_bounded_proportional_point_exists weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3 (final_conclusion_matrix_quadratic_forms_2 main_theorem_39 height_bounded_proportional_point_exists weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3)
    (even_iff_two_dvd.2 ((show 2 ∣ 8 by norm_num).trans (base_value_divisible_by_eight g)))
    ((matrix_set_nonempty g).period_lattice_property theta_quasi_periodicity_holds reduction_implies_equivalence_holds (base_value_nonzero g)) hM hd
    ((matrix_set_nonempty g).divisibility_conclusion theta_quasi_periodicity_holds reduction_implies_equivalence_holds theta_nonvanishing_holds derivation_nilpotence_bounded_matrix_quadratic_forms tangent_approximation_property_main (by positivity) hM
      ((show 4 ∣ 8 by norm_num).trans (base_value_divisible_by_eight g)) ((dvd_mul_right _ _).trans hd))

theorem enumeration_is_surjective (h : determinant_height_bound_statement e C) : height_bound_family (factorial_bound_product e) (specialized_composite_bound e C) := fun g =>
  ⟨enumeration_ne_zero e g, (base_value_divisible_by_eight g).mul_right _, divisor_witness_exists h (enumeration_ne_zero e g) dvd_rfl⟩

theorem computable_pair_exists :
    Computable def_factorial_power_bound ∧ Computable fun g => tower_degree_bound_matrix_quadratic_forms g (def_factorial_power_bound g) :=
  have h : Computable def_factorial_power_bound := by
    unfold def_factorial_power_bound
    fun_prop
  ⟨h, tower_degree_bound_computable.comp .id h⟩

theorem computable_of_computable_matrix_quadratic_forms_2 (he : Computable e) : Computable (size_based_bound e) := by
  have h := (schmidt_evertse_ferretti_toolkit.bound_computable he).comp
    ((computability_of_pair_functions tower_degree_bound_computable).2.comp (Computable.id.pair computable_pair_exists.1))
  unfold size_based_bound
  simpa only [id] using h

theorem enumeration_computable (he : Computable e) : Computable (factorial_bound_product e) := by
  have ⟨h₁, h₂⟩ := computable_pair_exists
  have h₃ := (computability_of_pair_functions tower_degree_bound_computable).1.comp (Computable.id.pair h₁)
  have h := number_field_discriminant_height_bounds.prime_ideal_containment_set.mul h₁ (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_factorial_computable_function_closure_5 (number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.add (computable_of_computable_matrix_quadratic_forms_2 he)
    (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul h₃ (number_field_discriminant_height_bounds.prime_ideal_containment_set.pow h₁ (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (.const 2) .id))) h₂)) h₂))
  unfold factorial_bound_product intermediate_bound
  simpa only [id, size_based_bound] using h

theorem computable_of_computable_matrix_quadratic_forms_3 (he : Computable e) (hC : Computable₂ C) : Computable₂ (specialized_composite_bound e C) := by
  have h₁ : Computable fun x : ℕ × ℕ => size_based_bound e x.1 := (computable_of_computable_matrix_quadratic_forms_2 he).comp .fst
  have h₂ : Computable fun g => auxiliary_height_coefficient (auxiliary_total_count g (factorial_bound_product e g) (4 * (g + 1).factorial)) :=
    computability_instance.comp (computable_composition_of_three_functions .id (enumeration_computable he) (by fun_prop))
  exact number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul h₁ (number_field_discriminant_height_bounds.prime_ideal_containment_set.add (h₂.comp .fst) (.const 1))) .snd)
    (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_nat_list_sum (number_field_discriminant_height_bounds.prime_ideal_containment_set.map (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_list_range_computable_function_closure_5 h₁) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end matrix_quadratic_forms_2
