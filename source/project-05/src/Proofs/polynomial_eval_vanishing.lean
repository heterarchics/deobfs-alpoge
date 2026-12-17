import Proofs.diophantine_height_resolution

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

namespace polynomial_relations_hold

theorem eval_homomorphism_two_var {S : Type} [CommRing S] {r : ℕ} (z : move_type r → S) (G : MvPolynomial (Fin 2) S) :
    eval z (subst_two_vars S r G) = eval_two_var_poly G (z move_type.reduce_a_x) (z move_type.reduce_b_x) := by
  have h : subst_two_vars S r G = rename ![move_type.reduce_a_x, move_type.reduce_b_x] G := by
    rw [subst_two_vars, rename_eq_aeval]
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [h, eval_rename, eval_two_var_poly]
  congr 2
  funext i
  fin_cases i <;> rfl

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem eval_product_of_parts (R : number_field_data_structure_height_bound_framework_4 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.ratio_map G K') (prod_X_pow_ex (𝓞 F) r) = ∏ j, R.part j ^ ex r j := by
  simp [prod_X_pow_ex, map_prod, number_field_data_structure_height_bound_framework_4.ratio_map]

theorem eval_equals_resultant (R : number_field_data_structure_height_bound_framework_4 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.ratio_map G K') (prod_X_pow_ex_minus_one (𝓞 F) r) = R.power_param := by
  simp [prod_X_pow_ex_minus_one, map_prod, number_field_data_structure_height_bound_framework_4.ratio_map, number_field_data_structure_height_bound_framework_4.power_param]

theorem eval_homomorphism_composition (R : number_field_data_structure_height_bound_framework_4 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.ratio_map G K') (subst_two_vars (𝓞 F) r (R.submodule_x G)) = R.gen_element_of_index_schanuel_main_existence G := by
  rw [eval_homomorphism_two_var]
  rfl

end polynomial_relations_hold

open polynomial_relations_hold in
theorem main_theorem_14 : polynomial_relations_hold := by
  intro F _ _ q r K' G B a b R hR i
  have boolean_component_weight := eval_homomorphism_composition R G K'
  have hp := eval_product_of_parts R G K'
  have hg := eval_equals_resultant R G K'
  match i with
  | 0 =>
    simp only [constraint_vector, Matrix.cons_val_zero, map_sub, map_mul, map_pow, eval_C, eval_X, boolean_component_weight]
    simp only [number_field_data_structure_height_bound_framework_4.ratio_map, Sum.elim_inl, Matrix.cons_val]
    rw [← hR.of_target]
    ring
  | 1 =>
    simp only [constraint_vector, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul, eval_C, eval_X, boolean_component_weight, hp]
    simp only [number_field_data_structure_height_bound_framework_4.ratio_map, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.split
  | 2 =>
    simp only [constraint_vector, Matrix.cons_val, map_sub, map_mul, eval_C, eval_X]
    simp only [number_field_data_structure_height_bound_framework_4.ratio_map, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.of_target
  | 3 =>
    simp only [constraint_vector, Matrix.cons_val, map_sub, map_mul, map_pow, eval_X, hg]
    simp only [number_field_data_structure_height_bound_framework_4.ratio_map, Sum.elim_inl, Matrix.cons_val, sub_self]
  | 4 =>
    simp only [constraint_vector, Matrix.cons_val, map_sub, map_add, map_mul, eval_C, eval_X]
    simp only [number_field_data_structure_height_bound_framework_4.ratio_map, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.bezout_identity_for_norm_derivative

end bounded_height_framework.height_bound_framework
