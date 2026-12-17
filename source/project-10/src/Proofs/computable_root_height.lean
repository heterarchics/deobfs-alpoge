import Proofs.root_height_computability
import Proofs.computable_height_framework

namespace bounded_height_framework.D

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem computable_sub_root_height_bounds_3 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem factorial_is_primrec_root_height_bounds_3 : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem computable_factorial_composition (hf : Computable f) : Computable fun a => (f a).factorial :=
  factorial_is_primrec_root_height_bounds_3.to_comp.comp hf
end

private theorem computable_fst_triple : Computable fun q : ℕ × ℕ × ℕ => q.1 := Computable.fst
private theorem exponential_factor : Computable fun q : ℕ × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
private theorem computable_snd_snd_triple : Computable fun q : ℕ × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd

private theorem computable_pair_composition : Computable fun q : ℕ × ℕ × ℕ => bound_intermediate q.1 q.2.1 := by
  unfold bound_intermediate spectral_decomposition_core
  exact computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 8) computable_fst_triple) (computable_pow_bounded_height_framework exponential_factor (computable_const_bound_expression_positivity 2))) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework computable_fst_triple exponential_factor) (computable_const_bound_expression_positivity 2)))
    (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) computable_fst_triple) (computable_sub_root_height_bounds_3 exponential_factor (computable_const_bound_expression_positivity 1)))

private theorem degree_bound_triple_computable : Computable fun q : ℕ × ℕ × ℕ => degree_bound_formula_root_height_bounds_3_3 q.1 q.2.1 q.2.2 := by
  unfold degree_bound_formula_root_height_bounds_3_3
  exact computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_factorial_composition exponential_factor) (computable_pow_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework exponential_factor (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework exponential_factor (computable_const_bound_expression_positivity 2)))
    (computable_pow_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework computable_fst_triple exponential_factor) (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 2))) (computable_mul_bounded_height_framework exponential_factor (computable_add_bounded_height_framework exponential_factor (computable_const_bound_expression_positivity 1))))) (computable_mul_bounded_height_framework exponential_factor (computable_add_bounded_height_framework exponential_factor (computable_const_bound_expression_positivity 1)))

private theorem shift_bound_triple_computable : Computable fun q : ℕ × ℕ × ℕ => shift_bound_param q.1 q.2.1 q.2.2 := by
  unfold shift_bound_param
  exact computable_add_bounded_height_framework computable_snd_snd_triple (computable_mul_bounded_height_framework exponential_factor (computable_mul_bounded_height_framework computable_fst_triple (computable_sub_root_height_bounds_3 exponential_factor (computable_const_bound_expression_positivity 1))))

private theorem degree_bound_param_triple_computable : Computable fun q : ℕ × ℕ × ℕ => degree_bound_param q.1 q.2.1 q.2.2 := by
  unfold degree_bound_param
  exact computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework computable_fst_triple exponential_factor) (computable_const_bound_expression_positivity 2)) (computable_add_bounded_height_framework (computable_add_bounded_height_framework shift_bound_triple_computable computable_snd_snd_triple) (computable_const_bound_expression_positivity 2))

private theorem computable_degree_count_pair_fn : Computable fun q : ℕ × ℕ × ℕ => degree_count_formula q.1 q.2.1 := by
  unfold degree_count_formula
  exact computable_add_bounded_height_framework (computable_mul_bounded_height_framework exponential_factor (computable_sub_root_height_bounds_3 (computable_mul_bounded_height_framework computable_fst_triple exponential_factor) (computable_const_bound_expression_positivity 1))) (computable_mul_bounded_height_framework exponential_factor (computable_mul_bounded_height_framework computable_fst_triple (computable_sub_root_height_bounds_3 exponential_factor (computable_const_bound_expression_positivity 1))))

private theorem computable_house_bound_pair_fn : Computable fun q : ℕ × ℕ × ℕ => house_bound_coefficient_root_height_bounds_3 q.1 q.2.1 := by
  unfold house_bound_coefficient_root_height_bounds_3
  exact computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 64) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework exponential_factor (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 6))) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework computable_fst_triple exponential_factor) (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 4))

private theorem computable_dim_upper_bound_pair_fn : Computable fun q : ℕ × ℕ × ℕ => dimension_bound_upper q.1 q.2.1 := by
  unfold dimension_bound_upper
  exact computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_sub_root_height_bounds_3 exponential_factor (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework computable_fst_triple exponential_factor) (computable_const_bound_expression_positivity 1)))
    (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) exponential_factor) (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) computable_fst_triple) exponential_factor) (computable_const_bound_expression_positivity 1)))

private theorem computable_dim_lower_bound_pair_fn : Computable fun q : ℕ × ℕ × ℕ => dimension_bound_lower q.1 q.2.1 := by
  unfold dimension_bound_lower
  exact computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_sub_root_height_bounds_3 exponential_factor (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework computable_fst_triple exponential_factor) (computable_const_bound_expression_positivity 1)))
    (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_sub_root_height_bounds_3 exponential_factor (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework computable_fst_triple exponential_factor) (computable_const_bound_expression_positivity 1)))

private theorem computable_helper_triple_fn : Computable fun q : ℕ × ℕ × ℕ => helper_nat_expression q.1 q.2.1 q.2.2 := by
  unfold helper_nat_expression
  have h3 : Computable fun q : ℕ × ℕ × ℕ => (3 * q.2.1 + 1) * (3 * q.1 * q.2.1 + 1) :=
    computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 3) exponential_factor) (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 3) computable_fst_triple) exponential_factor) (computable_const_bound_expression_positivity 1))
  have h2 : Computable fun q : ℕ × ℕ × ℕ => (2 * q.2.1 + 1) * (2 * q.1 * q.2.1 + 1) :=
    computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) exponential_factor) (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) computable_fst_triple) exponential_factor) (computable_const_bound_expression_positivity 1))
  exact computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework computable_snd_snd_triple (computable_add_bounded_height_framework h3 computable_dim_upper_bound_pair_fn)) (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework computable_house_bound_pair_fn h3) computable_dim_upper_bound_pair_fn) (computable_const_bound_expression_positivity 3)))
    (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework computable_snd_snd_triple (computable_add_bounded_height_framework h2 computable_dim_lower_bound_pair_fn)) (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework computable_house_bound_pair_fn h2) computable_dim_lower_bound_pair_fn) (computable_const_bound_expression_positivity 3)))

theorem computability_preservation_applied : computability_preservation_statement := by
  intro int_to_rat_coe cq_ne_zero
  have hr := degree_bound_triple_computable
  have hm : Computable fun q : ℕ × ℕ × ℕ => composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bounds_3_3 q.1 q.2.1 q.2.2 := by
    unfold composite_bound_param_root_height_bounds_3
    exact computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework hr (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_const_bound_expression_positivity 1) exponential_factor) degree_bound_param_triple_computable)) (computable_const_bound_expression_positivity 1)) shift_bound_triple_computable) degree_bound_param_triple_computable
  have h1 : Computable fun q : ℕ × ℕ × ℕ =>
      combined_height_function (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bounds_3_3) int_to_rat_coe q.1 q.2.1 q.2.2 := by
    unfold combined_height_function
    exact computable_add_bounded_height_framework hm (computable_mul_bounded_height_framework cq_ne_zero (computable_add_bounded_height_framework hm (computable_const_bound_expression_positivity 1)))
  have hg : Computable fun q : ℕ × ℕ × ℕ => composite_degree_bound_root_height_bounds_3 degree_bound_formula_root_height_bounds_3_3 q.1 q.2.1 q.2.2 := by
    unfold composite_degree_bound_root_height_bounds_3
    exact computable_mul_bounded_height_framework (computable_mul_bounded_height_framework computable_snd_snd_triple (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) computable_degree_count_pair_fn) (computable_const_bound_expression_positivity 2)))
      (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework hr (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework computable_fst_triple exponential_factor) exponential_factor) computable_fst_triple) (computable_const_bound_expression_positivity 6))) (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) computable_degree_count_pair_fn)) (computable_const_bound_expression_positivity 3))
  have h3 : Computable fun q : ℕ × ℕ × ℕ => combined_counting_function (composite_degree_bound_root_height_bounds_3 degree_bound_formula_root_height_bounds_3_3) helper_nat_expression q.1 q.2.1 q.2.2 := by
    unfold combined_counting_function
    exact computable_add_bounded_height_framework hg computable_helper_triple_fn
  have h5 : Computable fun q : ℕ × ℕ × ℕ => degree_bound_formula_root_height_bounds_3_2 degree_bound_formula_root_height_bounds_3_3 q.1 q.2.1 q.2.2 := by
    unfold degree_bound_formula_root_height_bounds_3_2
    exact computable_mul_bounded_height_framework computable_snd_snd_triple (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_const_bound_expression_positivity 1) (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) (computable_mul_bounded_height_framework exponential_factor (computable_mul_bounded_height_framework computable_fst_triple (computable_sub_root_height_bounds_3 exponential_factor (computable_const_bound_expression_positivity 1))))))
      (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_mul_bounded_height_framework hr (computable_add_bounded_height_framework exponential_factor (computable_const_bound_expression_positivity 1)))))
  unfold transformed_triple_function_via_composition combined_degree_bound_root_height_bounds_3
  exact computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework h1 (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework (computable_add_bounded_height_framework h3 h5) (computable_const_bound_expression_positivity 1))) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) computable_pair_composition) (computable_const_bound_expression_positivity 4))

end bounded_height_framework.D
