import Proofs.witt_weighted_homogeneous_ideal

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace weighted_homogeneous_ideal_bound

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem norm_set_monotone_membership {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans hγ

theorem single_coefficient_evaluation (m : ℕ) (v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1))) (k : ℕ) :
    dual_vector_sum_formula p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [dual_vector_sum_formula, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, monomial_weight]
  congr 1
  simp only [const_fin_fun, pow_succ]
  field_simp

theorem eval_monomial_in_filter (m : ℕ) (x : tree_truncation_data p (Fin 2) (computable_with_exp_bound K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (Λ * p ^ j / p ^ m)) (a : grid_index_type (const_fin_fun 2 (m + 1))) :
    ev K (const_fin_fun 2 (m + 1)) x (monomial a 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (Λ * dual_vector_sum_formula p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, dual_vector_sum_formula, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have boolean_component_weight : ev K (const_fin_fun 2 (m + 1)) x (X v) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 boolean_component_weight k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [weighted_sum_additive_in_finsupp, single_coefficient_evaluation]
    refine norm_set_monotone_membership (le_of_eq ?_) h
    ring

theorem ev_polynomial_valuation_bound (m : ℕ) (x : tree_truncation_data p (Fin 2) (computable_with_exp_bound K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (Λ * p ^ j / p ^ m)) (Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1)))
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 δ) : ev K (const_fin_fun 2 (m + 1)) x Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (norm_set_monotone_membership (mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hQ a ha) hΛ) (eval_monomial_in_filter m x Λ hx a))

end weighted_homogeneous_ideal_bound

open weighted_homogeneous_ideal_bound in
theorem main_result_weighted_homogeneous_ideal_bound_2 : weighted_homogeneous_ideal_bound := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := mul_mem_valuation_set_graded_ideal_witt_constructions_2
    (ev_polynomial_valuation_bound m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hP))
    (ev_polynomial_valuation_bound m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (mem_closed_sublevel_iff.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h

end bounded_height_framework.height_bound_framework.polynomial_data_structure
