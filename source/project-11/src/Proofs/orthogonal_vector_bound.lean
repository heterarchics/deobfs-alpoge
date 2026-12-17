import Proofs.witt_vector_complexity_bound
import Proofs.partition_function_bound
import Proofs.boltzmann_weight_fubini
import Proofs.weighted_homogeneous_witt_grading
import Proofs.teichmuller_valuation_filtration
import Proofs.teichmuller_binomial_expansion

namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open witt_vector_filtration_2 _root_.NumberField Module

theorem poly_growth_condition_holds : poly_growth_condition :=
  derive_polynomial_growth_condition (pigeonhole_implies_main_witt_vector (partition_implies_pigeonhole_digit_sum partition_function_bound_conjecture_witt_vector_filtration_2_2))
      (main_theorem_statement_witt_vector_filtration_2 teichmuller_coefficient_decomposition_holds)

theorem orthogonal_vector_bound (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin r → Fin R)
    (main_upper_bound_expression : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression) (x : Fin r → K)
    (hx : x ≠ 0)
    (hle : lhs L T h_infinite_place main_upper_bound_expression x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * degree_weight_finsupp x))
    (hlt : complexity_bound_exp r R (finrank ℚ K) n * (1 + sup_height_over_rows L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < degree_weight_finsupp x) :
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ degree_weight_finsupp y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + sup_height_over_rows L) := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  obtain ⟨y, hy0, hy, hh⟩ := poly_growth_condition_holds r R _ n hr K rfl L T h_infinite_place main_upper_bound_expression hF x hx
    (by
      rw [Real.rpow_def_of_pos (main_result_height_axioms_conjunction.2.2.1 K r x hx).1]
      refine hle.trans (le_of_eq (congrArg Real.exp ?_))
      rw [degree_weight_finsupp]
      field_simp)
    (by
      rw [place_product_bound, product_abs_norms_finite_places, Real.log_prod fun v _ => Nat.cast_ne_zero.2
        (Ideal.absNorm_eq_zero_iff.not.2 v.maximalIdeal.ne_bot)]
      exact hlt)
  exact ⟨y, hy0, hy, by simpa using hh⟩

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
