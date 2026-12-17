import Proofs.factorial_composite_bound
import Proofs.lattice_theta_classification

namespace matrix_quadratic_forms_2

open elimination_height_bounds multivariable_power_series_bounds

def scaled_enumeration_function (e : ℕ → ℕ) (g : ℕ) : ℕ := factorial_bound_product e g * bounding_constant_definition g

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem second_factor_divides_scaled_enumeration (e : ℕ → ℕ) (g : ℕ) : bounding_constant_definition g ∣ scaled_enumeration_function e g := dvd_mul_left _ _

theorem enumeration_satisfies_coverage (h : determinant_height_bound_statement e C) :
    height_bound_family (scaled_enumeration_function e) fun g => composite_bound_matrix_quadratic_forms e C g (scaled_enumeration_function e g) := fun g =>
  have z : scaled_enumeration_function e g ≠ 0 :=
    mul_ne_zero (enumeration_ne_zero e g) (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _))
  ⟨z, ((base_value_divisible_by_eight g).mul_right _).mul_right _, divisor_witness_exists h z (dvd_mul_right _ _)⟩

theorem scaled_enumeration_computable (he : Computable e) : Computable (scaled_enumeration_function e) := by
  have h : Computable fun g => tower_degree_bound_matrix_quadratic_forms g 2 := tower_degree_bound_computable.comp .id (.const 2)
  have h' : Computable bounding_constant_definition := by
    unfold bounding_constant_definition
    exact number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (.const 2) (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_factorial_computable_function_closure_5 (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (by fun_prop) h))
  unfold scaled_enumeration_function
  exact number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (enumeration_computable he) h'

theorem binary_function_computable (he : Computable e) (hC : Computable₂ C) {M : ℕ → ℕ} (hM : Computable M) :
    Computable₂ fun g => composite_bound_matrix_quadratic_forms e C g (M g) := by
  have h₁ : Computable fun x : ℕ × ℕ => size_based_bound e x.1 := (computable_of_computable_matrix_quadratic_forms_2 he).comp .fst
  have h₂ : Computable fun g => auxiliary_height_coefficient (auxiliary_total_count g (M g) (4 * (g + 1).factorial)) :=
    computability_instance.comp (computable_composition_of_three_functions .id hM (by fun_prop))
  exact number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul h₁ (number_field_discriminant_height_bounds.prime_ideal_containment_set.add (h₂.comp .fst) (.const 1))) .snd)
    (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_nat_list_sum (number_field_discriminant_height_bounds.prime_ideal_containment_set.map (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_list_range_computable_function_closure_5 h₁) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

theorem existence_computable_covering_pair (h : exists_computable_pair_relation_with_computability) :
    ∃ M C', Computable M ∧ Computable₂ C' ∧ height_bound_family M C' ∧ ∀ g, bounding_constant_definition g ∣ M g :=
  have ⟨e, _, he, hC, h⟩ := h
  ⟨_, _, scaled_enumeration_computable he, binary_function_computable he hC (scaled_enumeration_computable he), enumeration_satisfies_coverage h,
    second_factor_divides_scaled_enumeration e⟩

end matrix_quadratic_forms_2
