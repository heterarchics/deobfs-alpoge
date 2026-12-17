module
public import Proofs.witt_vector_polynomials_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.witt_vector_teichmuller_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

private theorem finsupp_single_eval_eq_one_witt_vector_teichmuller_main (p : ℕ) [Fact p.Prime] {κ : Type} {n : ℕ} (hn : 0 < n) (v : tree_node_tree_pullback_submodule fun _ : κ => n)
    (boolean_component_weight : v.1.2 = 0) : dual_vector_sum_formula p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [dual_vector_sum_formula, Finsupp.weight_single]
  simp only [monomial_weight, boolean_component_weight, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  rw [show (p : ℝ) ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
  push_cast
  field_simp

theorem constant_coeff_power_in_ideal_witt_vector_teichmuller_main_3 : constant_coeff_power_in_ideal_witt_vector_teichmuller_main_2 := by
  intro p _ K _ _ n k ι κ r q hn hk
  classical
  let v : tree_node_tree_pullback_submodule fun _ : κ => n := ⟨(q, 0), hn⟩
  have total_coeff_degree := finsupp_single_eval_eq_one_witt_vector_teichmuller_main p hn v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), ?_, ?_⟩
  · rw [X_pow_eq_monomial]
    refine ⟨?_, ?_⟩
    · rw [weight_ge_submodule_graded_ideal_witt_constructions_2, SetLike.mem_coe, mem_restrictSupport_iff]
      simp [support_monomial, total_coeff_degree]
    · rw [weight_le_submodule_graded_ideal_witt_constructions_2, SetLike.mem_coe, mem_restrictSupport_iff]
      simp only [support_monomial, one_ne_zero, ite_false, Finset.coe_singleton, Set.singleton_subset_iff,
        Set.mem_ofPred_eq, total_coeff_degree]
      exact_mod_cast hk
  · rw [AlgHom.toLinearMap_apply, map_pow, ev, aeval_X]

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.witt_vector_teichmuller_main
