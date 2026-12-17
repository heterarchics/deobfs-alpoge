import Proofs.explicit_height_formula
import Proofs.quadratic_form_height_bound_3

namespace matrix_quadratic_forms_2

open elimination_height_bounds

def bounding_function_composite (e C : ℕ → ℕ → ℕ) (g k N d : ℕ) : ℕ :=
  (final_bound_matrix_quadratic_forms e C g N (auxiliary_factorial_bound g k N d) + 1) * auxiliary_factorial_bound g k N d

def computability_conjunction_matrix_quadratic_forms : Prop :=
  (∀ e C, (determinant_height_bound_statement e C → ∀ g k N n, valid_parameters_condition g N →
      bounded_degree_extension_existence_matrix_quadratic_forms g k N n (explicit_height_bound_formula_matrix_quadratic_forms e C g k N n) (·.natAbs ≤ n)) ∧ (Computable e → Computable₂ C →
        Computable fun x : (ℕ × ℕ) × ℕ × ℕ => explicit_height_bound_formula_matrix_quadratic_forms e C x.1.1 x.1.2 x.2.1 x.2.2)) ∧
  ∀ e C : ℕ → ℕ → ℕ, (∀ g k N d, valid_parameters_condition g N → (∀ t ≤ auxiliary_factorial_bound g k N d, height_bound_condition_elimination_height_bounds t (e t) (C t)) →
      bounded_degree_extension_existence_matrix_quadratic_forms g k N d (bounding_function_composite e C g k N d) fun _ => True) ∧ (Computable₂ e → Computable₂ C →
        Computable fun x : (ℕ × ℕ) × ℕ × ℕ => bounding_function_composite e C x.1.1 x.1.2 x.2.1 x.2.2)

attribute [local irreducible] Computable in
theorem computability_conjunction_holds_matrix_quadratic_forms : computability_conjunction_matrix_quadratic_forms := by
  refine ⟨fun e C => ⟨fun h _ k _ n level => explicit_height_bound_realization h level k n, fun he hC =>
    height_bound_formula_is_computable he hC (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)⟩, fun e C =>
    ⟨fun g k N d level h => height_bound_from_log_height_estimate level fun _ _ L _ _ _ _ o η deg _ density_zero_filter _ =>
      ((main_existence_result_matrix_quadratic_forms e C).1 g N _ level.1 level.2.1).1 (.trans (by decide) level.2.2) h L o η deg trivial density_zero_filter,
      fun he hC => ?_⟩⟩
  have hd : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => auxiliary_factorial_bound x.1.1 x.1.2 x.2.1 x.2.2 := by
    unfold auxiliary_factorial_bound
    fun_prop
  exact number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (number_field_discriminant_height_bounds.prime_ideal_containment_set.add (computable_of_computable_e_C_d_matrix_quadratic_forms_2 (by fun_prop) (by fun_prop) he hC hd) (.const 1)) hd

end matrix_quadratic_forms_2
