import Proofs.teichmuller_witt_eval

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_4 (index_type_v1 nat_weight_function indicator_nonneg_real support_exact_submodule)

variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]

private theorem teichmuller_coefficient_formula_diophantine_approximation_main_9 (k : ℕ) (τ : ι → ℝ) (x : index_type_v1 ι Unit s → witt_vector_over_Zp p)
    (c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l : index_type_v1 ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ nat_weight_function n k τ l) * x l).coeff j = c ^ (nat_weight_function n k τ l * p ^ j) * (x l).coeff j := by
  rw [valuation_weight_filtration.teichmuller_times_witt_coeff, ← pow_mul]

private theorem teichmuller_evaluation_factorization (k : ℕ) (τ : ι → ℝ) (x : index_type_v1 ι Unit s → witt_vector_over_Zp p) (c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (a : grid_index_type (fun _ : index_type_v1 ι Unit s => n)) (r : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ nat_weight_function n k τ l) * x l) (monomial a r) =
      c ^ indicator_nonneg_real p n k τ a * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n) x (monomial a r) := by
  simp only [ev, aeval_monomial, teichmuller_coefficient_formula_diophantine_approximation_main_9, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (nat_weight_function n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ indicator_nonneg_real p n k τ a := by
    simp only [bounded_height_framework.E.diophantine_approximation_main_4.indicator_nonneg_real, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring

theorem teichmuller_scalar_property_conclusion : teichmuller_scalar_property := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, indicator_nonneg_real p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [teichmuller_evaluation_factorization, hsupp a ha]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
