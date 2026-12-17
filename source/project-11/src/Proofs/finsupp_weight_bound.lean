import Proofs.witt_frobenius_weighted

open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

namespace bounded_height_framework.witt_vector_weighted_frobenius

theorem finsupp_weight_mul {σ : Type*} (s : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => s * (w v : ℤ)) a = s * Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

theorem binary_digit_weight_sum (p : ℕ) {m : ℕ} (b : grid_index_type (const_fin_fun 2 (m + 1))) :
    level_weight p b 0 + level_weight p b 1 = matrix_witt_frobenius_action.wt p b := by
  simp only [level_weight, matrix_witt_frobenius_action.wt, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib,
    ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

theorem eval_monomial_weight_bound_witt_vector_weighted_frobenius {u ω : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ}
    {z : witt_vector_family p (Fin 2) (computable_with_exp_bound K (const_fin_fun 2 (m + 1)))}
    (hz : ∀ v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)), (z v.1.1).coeff v.1.2 ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (ω v))
    (a : grid_index_type (const_fin_fun 2 (m + 1))) :
    ∀ b ∈ (ev K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine valuation_weight_filtration.weight_filtration_mem_iff.1 (valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_exact_weight _ (fun r => ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]
    exact valuation_weight_filtration.constant_in_weight_filtration_zero u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem coeff_filtration_bound {ι : Type} {dep : ι → ℕ} (l : ι) {u : tree_node_tree_pullback_submodule dep → ℤ} {c : ℕ → ℤ}
    (hc : 0 ≤ c 0) (hle : ∀ j (hj : j < dep l), 0 < j → u ⟨(l, j), hj⟩ ≤ c j) (j : ℕ) :
    (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p dep K l).coeff).coeff j ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (c j) := by
  simp only [valuation_weight_filtration.unit_witt_vector, teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with sieve_bound hj
  · subst sieve_bound
    exact valuation_weight_filtration.weight_filtration_monotone u hc (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).one
  · exact valuation_weight_filtration.weight_filtration_monotone u (hle j hj (Nat.pos_of_ne_zero sieve_bound)) (valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration u _)
  · exact zero_mem _

end bounded_height_framework.witt_vector_weighted_frobenius
