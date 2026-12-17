import Proofs.root_height_computability
import Proofs.computable_height_framework

namespace bounded_height_framework_2.D

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem computable_sub_root_height_bounds_3 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem primrec_nat_factorial_gaussian_theta_transformations : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem computable_factorial_composition (hf : Computable f) : Computable fun a => (f a).factorial :=
  primrec_nat_factorial_gaussian_theta_transformations.to_comp.comp hf
end

private theorem vector_height : Computable fun q : ℕ × ℕ × ℕ => q.1 := Computable.fst
private theorem total_height : Computable fun q : ℕ × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
private theorem computable_snd_snd_triple : Computable fun q : ℕ × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd

private theorem computable_pair_composition : Computable fun q : ℕ × ℕ × ℕ => term_nat_zero q.1 q.2.1 := by
  unfold term_nat_zero spectral_decomposition_core
  exact completion_additive (mu_smul (mu_smul (mu_smul (computable_const_bound_expression_positivity 8) vector_height) (computable_pow_bounded_height_framework total_height (computable_const_bound_expression_positivity 2))) (completion_additive (mu_smul vector_height total_height) (computable_const_bound_expression_positivity 2)))
    (mu_smul (mu_smul (computable_const_bound_expression_positivity 2) vector_height) (computable_sub_root_height_bounds_3 total_height (computable_const_bound_expression_positivity 1)))

private theorem degree_bound_triple_computable : Computable fun q : ℕ × ℕ × ℕ => degree_bound_formula_root_height_bounds_3_3 q.1 q.2.1 q.2.2 := by
  unfold degree_bound_formula_root_height_bounds_3_3
  exact completion_additive (mu_smul (computable_factorial_composition total_height) (computable_pow_bounded_height_framework (mu_smul (mu_smul (completion_additive total_height (computable_const_bound_expression_positivity 1)) (completion_additive total_height (computable_const_bound_expression_positivity 2)))
    (computable_pow_bounded_height_framework (completion_additive (mu_smul vector_height total_height) (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 2))) (mu_smul total_height (completion_additive total_height (computable_const_bound_expression_positivity 1))))) (mu_smul total_height (completion_additive total_height (computable_const_bound_expression_positivity 1)))

private theorem shift_bound_triple_computable : Computable fun q : ℕ × ℕ × ℕ => shift_bound_param q.1 q.2.1 q.2.2 := by
  unfold shift_bound_param
  exact completion_additive computable_snd_snd_triple (mu_smul total_height (mu_smul vector_height (computable_sub_root_height_bounds_3 total_height (computable_const_bound_expression_positivity 1))))

private theorem degree_bound_param_triple_computable : Computable fun q : ℕ × ℕ × ℕ => degree_bound_param q.1 q.2.1 q.2.2 := by
  unfold degree_bound_param
  exact mu_smul (completion_additive (mu_smul vector_height total_height) (computable_const_bound_expression_positivity 2)) (completion_additive (completion_additive shift_bound_triple_computable computable_snd_snd_triple) (computable_const_bound_expression_positivity 2))

private theorem computable_degree_count_pair_fn : Computable fun q : ℕ × ℕ × ℕ => degree_count_formula q.1 q.2.1 := by
  unfold degree_count_formula
  exact completion_additive (mu_smul total_height (computable_sub_root_height_bounds_3 (mu_smul vector_height total_height) (computable_const_bound_expression_positivity 1))) (mu_smul total_height (mu_smul vector_height (computable_sub_root_height_bounds_3 total_height (computable_const_bound_expression_positivity 1))))

private theorem computable_house_bound_pair_fn : Computable fun q : ℕ × ℕ × ℕ => house_bound_coefficient_root_height_bounds_3 q.1 q.2.1 := by
  unfold house_bound_coefficient_root_height_bounds_3
  exact mu_smul (mu_smul (computable_const_bound_expression_positivity 64) (computable_pow_bounded_height_framework (completion_additive total_height (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 6))) (computable_pow_bounded_height_framework (completion_additive (mu_smul vector_height total_height) (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 4))

private theorem computable_dim_upper_bound_pair_fn : Computable fun q : ℕ × ℕ × ℕ => dimension_bound_upper q.1 q.2.1 := by
  unfold dimension_bound_upper
  exact completion_additive (mu_smul (completion_additive (computable_sub_root_height_bounds_3 total_height (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 1)) (completion_additive (mu_smul vector_height total_height) (computable_const_bound_expression_positivity 1)))
    (mu_smul (completion_additive (mu_smul (computable_const_bound_expression_positivity 2) total_height) (computable_const_bound_expression_positivity 1)) (completion_additive (mu_smul (mu_smul (computable_const_bound_expression_positivity 2) vector_height) total_height) (computable_const_bound_expression_positivity 1)))

private theorem computable_dim_lower_bound_pair_fn : Computable fun q : ℕ × ℕ × ℕ => dimension_bound_lower q.1 q.2.1 := by
  unfold dimension_bound_lower
  exact completion_additive (mu_smul (completion_additive (computable_sub_root_height_bounds_3 total_height (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 1)) (completion_additive (mu_smul vector_height total_height) (computable_const_bound_expression_positivity 1)))
    (mu_smul (completion_additive (computable_sub_root_height_bounds_3 total_height (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 1)) (completion_additive (mu_smul vector_height total_height) (computable_const_bound_expression_positivity 1)))

private theorem computable_helper_triple_fn : Computable fun q : ℕ × ℕ × ℕ => helper_nat_expression q.1 q.2.1 q.2.2 := by
  unfold helper_nat_expression
  have h3 : Computable fun q : ℕ × ℕ × ℕ => (3 * q.2.1 + 1) * (3 * q.1 * q.2.1 + 1) :=
    mu_smul (completion_additive (mu_smul (computable_const_bound_expression_positivity 3) total_height) (computable_const_bound_expression_positivity 1)) (completion_additive (mu_smul (mu_smul (computable_const_bound_expression_positivity 3) vector_height) total_height) (computable_const_bound_expression_positivity 1))
  have h2 : Computable fun q : ℕ × ℕ × ℕ => (2 * q.2.1 + 1) * (2 * q.1 * q.2.1 + 1) :=
    mu_smul (completion_additive (mu_smul (computable_const_bound_expression_positivity 2) total_height) (computable_const_bound_expression_positivity 1)) (completion_additive (mu_smul (mu_smul (computable_const_bound_expression_positivity 2) vector_height) total_height) (computable_const_bound_expression_positivity 1))
  exact completion_additive (mu_smul (mu_smul computable_snd_snd_triple (completion_additive h3 computable_dim_upper_bound_pair_fn)) (completion_additive (completion_additive (completion_additive computable_house_bound_pair_fn h3) computable_dim_upper_bound_pair_fn) (computable_const_bound_expression_positivity 3)))
    (mu_smul (mu_smul computable_snd_snd_triple (completion_additive h2 computable_dim_lower_bound_pair_fn)) (completion_additive (completion_additive (completion_additive computable_house_bound_pair_fn h2) computable_dim_lower_bound_pair_fn) (computable_const_bound_expression_positivity 3)))

theorem computability_preservation_applied : computability_preservation_statement := by
  intro int_to_rat_coe cq_ne_zero
  have hr := degree_bound_triple_computable
  have hm : Computable fun q : ℕ × ℕ × ℕ => composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bounds_3_3 q.1 q.2.1 q.2.2 := by
    unfold composite_bound_param_root_height_bounds_3
    exact completion_additive (completion_additive (completion_additive (mu_smul hr (completion_additive (completion_additive (computable_const_bound_expression_positivity 1) total_height) degree_bound_param_triple_computable)) (computable_const_bound_expression_positivity 1)) shift_bound_triple_computable) degree_bound_param_triple_computable
  have h1 : Computable fun q : ℕ × ℕ × ℕ =>
      combined_height_function (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bounds_3_3) int_to_rat_coe q.1 q.2.1 q.2.2 := by
    unfold combined_height_function
    exact completion_additive hm (mu_smul cq_ne_zero (completion_additive hm (computable_const_bound_expression_positivity 1)))
  have hg : Computable fun q : ℕ × ℕ × ℕ => composite_degree_bound_root_height_bounds_3 degree_bound_formula_root_height_bounds_3_3 q.1 q.2.1 q.2.2 := by
    unfold composite_degree_bound_root_height_bounds_3
    exact mu_smul (mu_smul computable_snd_snd_triple (completion_additive (mu_smul (computable_const_bound_expression_positivity 2) computable_degree_count_pair_fn) (computable_const_bound_expression_positivity 2)))
      (completion_additive (completion_additive (mu_smul hr (completion_additive (completion_additive (completion_additive (mu_smul vector_height total_height) total_height) vector_height) (computable_const_bound_expression_positivity 6))) (mu_smul (computable_const_bound_expression_positivity 2) computable_degree_count_pair_fn)) (computable_const_bound_expression_positivity 3))
  have h3 : Computable fun q : ℕ × ℕ × ℕ => combined_counting_function (composite_degree_bound_root_height_bounds_3 degree_bound_formula_root_height_bounds_3_3) helper_nat_expression q.1 q.2.1 q.2.2 := by
    unfold combined_counting_function
    exact completion_additive hg computable_helper_triple_fn
  have h5 : Computable fun q : ℕ × ℕ × ℕ => dim_bound_linear_scaled degree_bound_formula_root_height_bounds_3_3 q.1 q.2.1 q.2.2 := by
    unfold dim_bound_linear_scaled
    exact mu_smul computable_snd_snd_triple (completion_additive (completion_additive (computable_const_bound_expression_positivity 1) (mu_smul (computable_const_bound_expression_positivity 4) (mu_smul total_height (mu_smul vector_height (computable_sub_root_height_bounds_3 total_height (computable_const_bound_expression_positivity 1))))))
      (mu_smul (computable_const_bound_expression_positivity 2) (mu_smul hr (completion_additive total_height (computable_const_bound_expression_positivity 1)))))
  unfold transformed_triple_function_via_composition combined_degree_bound_root_height_bounds_3
  exact mu_smul (mu_smul (completion_additive h1 (computable_const_bound_expression_positivity 1)) (completion_additive (completion_additive h3 h5) (computable_const_bound_expression_positivity 1))) (completion_additive (mu_smul (computable_const_bound_expression_positivity 4) computable_pair_composition) (computable_const_bound_expression_positivity 4))

end bounded_height_framework_2.D
