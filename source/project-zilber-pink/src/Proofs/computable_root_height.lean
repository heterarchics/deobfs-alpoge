import Proofs.root_height_computability
import Proofs.computable_height_framework

namespace bounded_height_framework.D

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem v_subset_x (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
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
private theorem total_height : Computable fun q : ℕ × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
private theorem computable_snd_snd_triple : Computable fun q : ℕ × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd

private theorem computable_pair_composition : Computable fun q : ℕ × ℕ × ℕ => d_scaler_nonzero q.1 q.2.1 := by
  unfold d_scaler_nonzero spectral_decomposition_core
  exact composition_respects_addition (sandwich_mul_distrib (sandwich_mul_distrib (sandwich_mul_distrib (computable_const_bound_expression_positivity 8) computable_fst_triple) (integral_pow_diff total_height (computable_const_bound_expression_positivity 2))) (composition_respects_addition (sandwich_mul_distrib computable_fst_triple total_height) (computable_const_bound_expression_positivity 2)))
    (sandwich_mul_distrib (sandwich_mul_distrib (computable_const_bound_expression_positivity 2) computable_fst_triple) (v_subset_x total_height (computable_const_bound_expression_positivity 1)))

private theorem degree_bound_triple_computable : Computable fun q : ℕ × ℕ × ℕ => degree_bound_formula_root_height_bounds_3_3 q.1 q.2.1 q.2.2 := by
  unfold degree_bound_formula_root_height_bounds_3_3
  exact composition_respects_addition (sandwich_mul_distrib (computable_factorial_composition total_height) (integral_pow_diff (sandwich_mul_distrib (sandwich_mul_distrib (composition_respects_addition total_height (computable_const_bound_expression_positivity 1)) (composition_respects_addition total_height (computable_const_bound_expression_positivity 2)))
    (integral_pow_diff (composition_respects_addition (sandwich_mul_distrib computable_fst_triple total_height) (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 2))) (sandwich_mul_distrib total_height (composition_respects_addition total_height (computable_const_bound_expression_positivity 1))))) (sandwich_mul_distrib total_height (composition_respects_addition total_height (computable_const_bound_expression_positivity 1)))

private theorem shift_bound_triple_computable : Computable fun q : ℕ × ℕ × ℕ => shift_bound_param q.1 q.2.1 q.2.2 := by
  unfold shift_bound_param
  exact composition_respects_addition computable_snd_snd_triple (sandwich_mul_distrib total_height (sandwich_mul_distrib computable_fst_triple (v_subset_x total_height (computable_const_bound_expression_positivity 1))))

private theorem degree_bound_param_triple_computable : Computable fun q : ℕ × ℕ × ℕ => degree_bound_param q.1 q.2.1 q.2.2 := by
  unfold degree_bound_param
  exact sandwich_mul_distrib (composition_respects_addition (sandwich_mul_distrib computable_fst_triple total_height) (computable_const_bound_expression_positivity 2)) (composition_respects_addition (composition_respects_addition shift_bound_triple_computable computable_snd_snd_triple) (computable_const_bound_expression_positivity 2))

private theorem computable_degree_count_pair_fn : Computable fun q : ℕ × ℕ × ℕ => degree_count_formula q.1 q.2.1 := by
  unfold degree_count_formula
  exact composition_respects_addition (sandwich_mul_distrib total_height (v_subset_x (sandwich_mul_distrib computable_fst_triple total_height) (computable_const_bound_expression_positivity 1))) (sandwich_mul_distrib total_height (sandwich_mul_distrib computable_fst_triple (v_subset_x total_height (computable_const_bound_expression_positivity 1))))

private theorem computable_house_bound_pair_fn : Computable fun q : ℕ × ℕ × ℕ => house_bound_coefficient_root_height_bounds_3 q.1 q.2.1 := by
  unfold house_bound_coefficient_root_height_bounds_3
  exact sandwich_mul_distrib (sandwich_mul_distrib (computable_const_bound_expression_positivity 64) (integral_pow_diff (composition_respects_addition total_height (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 6))) (integral_pow_diff (composition_respects_addition (sandwich_mul_distrib computable_fst_triple total_height) (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 4))

private theorem computable_dim_upper_bound_pair_fn : Computable fun q : ℕ × ℕ × ℕ => dimension_bound_upper q.1 q.2.1 := by
  unfold dimension_bound_upper
  exact composition_respects_addition (sandwich_mul_distrib (composition_respects_addition (v_subset_x total_height (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 1)) (composition_respects_addition (sandwich_mul_distrib computable_fst_triple total_height) (computable_const_bound_expression_positivity 1)))
    (sandwich_mul_distrib (composition_respects_addition (sandwich_mul_distrib (computable_const_bound_expression_positivity 2) total_height) (computable_const_bound_expression_positivity 1)) (composition_respects_addition (sandwich_mul_distrib (sandwich_mul_distrib (computable_const_bound_expression_positivity 2) computable_fst_triple) total_height) (computable_const_bound_expression_positivity 1)))

private theorem computable_dim_lower_bound_pair_fn : Computable fun q : ℕ × ℕ × ℕ => dimension_bound_lower q.1 q.2.1 := by
  unfold dimension_bound_lower
  exact composition_respects_addition (sandwich_mul_distrib (composition_respects_addition (v_subset_x total_height (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 1)) (composition_respects_addition (sandwich_mul_distrib computable_fst_triple total_height) (computable_const_bound_expression_positivity 1)))
    (sandwich_mul_distrib (composition_respects_addition (v_subset_x total_height (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 1)) (composition_respects_addition (sandwich_mul_distrib computable_fst_triple total_height) (computable_const_bound_expression_positivity 1)))

private theorem computable_helper_triple_fn : Computable fun q : ℕ × ℕ × ℕ => helper_nat_expression q.1 q.2.1 q.2.2 := by
  unfold helper_nat_expression
  have h3 : Computable fun q : ℕ × ℕ × ℕ => (3 * q.2.1 + 1) * (3 * q.1 * q.2.1 + 1) :=
    sandwich_mul_distrib (composition_respects_addition (sandwich_mul_distrib (computable_const_bound_expression_positivity 3) total_height) (computable_const_bound_expression_positivity 1)) (composition_respects_addition (sandwich_mul_distrib (sandwich_mul_distrib (computable_const_bound_expression_positivity 3) computable_fst_triple) total_height) (computable_const_bound_expression_positivity 1))
  have h2 : Computable fun q : ℕ × ℕ × ℕ => (2 * q.2.1 + 1) * (2 * q.1 * q.2.1 + 1) :=
    sandwich_mul_distrib (composition_respects_addition (sandwich_mul_distrib (computable_const_bound_expression_positivity 2) total_height) (computable_const_bound_expression_positivity 1)) (composition_respects_addition (sandwich_mul_distrib (sandwich_mul_distrib (computable_const_bound_expression_positivity 2) computable_fst_triple) total_height) (computable_const_bound_expression_positivity 1))
  exact composition_respects_addition (sandwich_mul_distrib (sandwich_mul_distrib computable_snd_snd_triple (composition_respects_addition h3 computable_dim_upper_bound_pair_fn)) (composition_respects_addition (composition_respects_addition (composition_respects_addition computable_house_bound_pair_fn h3) computable_dim_upper_bound_pair_fn) (computable_const_bound_expression_positivity 3)))
    (sandwich_mul_distrib (sandwich_mul_distrib computable_snd_snd_triple (composition_respects_addition h2 computable_dim_lower_bound_pair_fn)) (composition_respects_addition (composition_respects_addition (composition_respects_addition computable_house_bound_pair_fn h2) computable_dim_lower_bound_pair_fn) (computable_const_bound_expression_positivity 3)))

theorem computability_preservation_applied : computability_preservation_statement := by
  intro int_to_rat_coe cq_ne_zero
  have hr := degree_bound_triple_computable
  have hm : Computable fun q : ℕ × ℕ × ℕ => composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bounds_3_3 q.1 q.2.1 q.2.2 := by
    unfold composite_bound_param_root_height_bounds_3
    exact composition_respects_addition (composition_respects_addition (composition_respects_addition (sandwich_mul_distrib hr (composition_respects_addition (composition_respects_addition (computable_const_bound_expression_positivity 1) total_height) degree_bound_param_triple_computable)) (computable_const_bound_expression_positivity 1)) shift_bound_triple_computable) degree_bound_param_triple_computable
  have h1 : Computable fun q : ℕ × ℕ × ℕ =>
      combined_height_function (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bounds_3_3) int_to_rat_coe q.1 q.2.1 q.2.2 := by
    unfold combined_height_function
    exact composition_respects_addition hm (sandwich_mul_distrib cq_ne_zero (composition_respects_addition hm (computable_const_bound_expression_positivity 1)))
  have hg : Computable fun q : ℕ × ℕ × ℕ => composite_degree_bound_root_height_bounds_3 degree_bound_formula_root_height_bounds_3_3 q.1 q.2.1 q.2.2 := by
    unfold composite_degree_bound_root_height_bounds_3
    exact sandwich_mul_distrib (sandwich_mul_distrib computable_snd_snd_triple (composition_respects_addition (sandwich_mul_distrib (computable_const_bound_expression_positivity 2) computable_degree_count_pair_fn) (computable_const_bound_expression_positivity 2)))
      (composition_respects_addition (composition_respects_addition (sandwich_mul_distrib hr (composition_respects_addition (composition_respects_addition (composition_respects_addition (sandwich_mul_distrib computable_fst_triple total_height) total_height) computable_fst_triple) (computable_const_bound_expression_positivity 6))) (sandwich_mul_distrib (computable_const_bound_expression_positivity 2) computable_degree_count_pair_fn)) (computable_const_bound_expression_positivity 3))
  have h3 : Computable fun q : ℕ × ℕ × ℕ => combined_counting_function (composite_degree_bound_root_height_bounds_3 degree_bound_formula_root_height_bounds_3_3) helper_nat_expression q.1 q.2.1 q.2.2 := by
    unfold combined_counting_function
    exact composition_respects_addition hg computable_helper_triple_fn
  have h5 : Computable fun q : ℕ × ℕ × ℕ => degree_bound_formula_root_height_bounds_3_2 degree_bound_formula_root_height_bounds_3_3 q.1 q.2.1 q.2.2 := by
    unfold degree_bound_formula_root_height_bounds_3_2
    exact sandwich_mul_distrib computable_snd_snd_triple (composition_respects_addition (composition_respects_addition (computable_const_bound_expression_positivity 1) (sandwich_mul_distrib (computable_const_bound_expression_positivity 4) (sandwich_mul_distrib total_height (sandwich_mul_distrib computable_fst_triple (v_subset_x total_height (computable_const_bound_expression_positivity 1))))))
      (sandwich_mul_distrib (computable_const_bound_expression_positivity 2) (sandwich_mul_distrib hr (composition_respects_addition total_height (computable_const_bound_expression_positivity 1)))))
  unfold transformed_triple_function_via_composition combined_degree_bound_root_height_bounds_3
  exact sandwich_mul_distrib (sandwich_mul_distrib (composition_respects_addition h1 (computable_const_bound_expression_positivity 1)) (composition_respects_addition (composition_respects_addition h3 h5) (computable_const_bound_expression_positivity 1))) (composition_respects_addition (sandwich_mul_distrib (computable_const_bound_expression_positivity 4) computable_pair_composition) (computable_const_bound_expression_positivity 4))

end bounded_height_framework.D
