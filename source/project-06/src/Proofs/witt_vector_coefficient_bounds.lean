import Proofs.witt_vector_approximation_4
import Proofs.graded_weight_subalgebra

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_4.graded_weight_subalgebra

namespace coeff_weight_membership

theorem witt_vector_map_teichmuller_property {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (m : ℕ)
    (c : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtered_subalgebra_def (ι := ι) (φ := Unit) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ) 0 m
      (WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : bounded_height_framework.E.diophantine_approximation_main_4.index_type_v1 ι Unit s => n)) c) := by
  have hk : ∀ x : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (fun _ : bounded_height_framework.E.diophantine_approximation_main_4.index_type_v1 ι Unit s => n)) x ∈
      (filtered_subalgebra_def (ι := ι) (φ := Unit) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ).F 0 := by
    intro x
    change _ ∈ weightedHomogeneousSubmodule _ _ _
    rw [mem_weightedHomogeneousSubmodule, MvPolynomial.algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  exact valuation_weight_filtration.coeff_in_filter_scaled.card_le_pow_self hk c

end coeff_weight_membership

open coeff_weight_membership in
theorem coeff_weight_membership_proof : coeff_weight_membership := by
  intro ι κ _ _ n s k τ u p _ ρ E hE i j _
  apply weighted_homogeneous_mem_submodule
  have key : valuation_weight_filtration.coeff_in_filter_scaled (filtered_subalgebra_def (ι := ι) (φ := Unit) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ) (E i : ℤ) j
      (eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions (s := s) n k τ E ρ u) (Sum.inl i)) := by
    simp only [eval_witt_polynomial_diophantine_approximation_main_9, height_product_height_and_lattice_definitions, weighted_degree_shift_diophantine_approximation_main_9]
    rw [← coe_eval₂Hom, map_sum]
    refine valuation_weight_filtration.coeff_in_filter_scaled.eval_finset_sum_valuation_height_bounds_5 fun a ha => ?_
    rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
    refine ((witt_vector_map_teichmuller_property p n k τ j _).mul (witt_vector_product_bound _ _ _ (fun v => (bounded_height_framework.E.diophantine_approximation_main_4.nat_weight_function n k τ v : ℤ))
      fun v _ => witt_vector_single_element p _ n k τ v j)).approx_eq_gamma ?_
    rw [zero_add, weight_as_sum_over_support, extend_weight_to_target (φ := Unit) (s := s) n k τ _ a (hE i a ha)]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
