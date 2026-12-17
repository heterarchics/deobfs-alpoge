import Proofs.diophantine_height_bounds_2

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework.E.diophantine_approximation_main_3 (count_bound_formula entropy_bound_function)

namespace finsupp_weight_bounds

theorem tau_coefficient_quadratic_bound {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) :
    entropy_bound_function n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold entropy_bound_function count_bound_formula
  rw [Nat.ceil_le]
  have h := (hτ l).2
  push_cast
  nlinarith [(hτ l).1, show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

theorem weight_le_b_times_total_exponent {ι : Type} (w : ι → ℕ) (C : ℕ) (hw : ∀ l, w l ≤ C) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ C * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm C]
  exact Nat.mul_le_mul_left _ (hw l)

end finsupp_weight_bounds

open finsupp_weight_bounds in
theorem total_degree_weight_bounds_holds : total_degree_and_weight_bounds := by
  intro F _ _ ι κ n k τ ρ R _ σ hτ total_coeff_degree i
  have hsub := support_map_subset σ (ρ i)
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · exact Finset.sup_le fun a ha => (le_totalDegree (hsub ha)).trans (total_coeff_degree i)
  · exact Finset.le_sup (f := fun a => Finsupp.weight (entropy_bound_function n k τ) a) (hsub ha)
  · refine Finset.sup_le fun a ha => ?_
    calc Finsupp.weight (entropy_bound_function n k τ) a ≤ (n + 1) * k ^ 2 * a.sum fun _ e => e :=
          weight_le_b_times_total_exponent _ _ (tau_coefficient_quadratic_bound n k τ hτ) a
      _ ≤ (n + 1) * k ^ 2 * k := Nat.mul_le_mul_left _ ((le_totalDegree ha).trans (total_coeff_degree i))
      _ = (n + 1) * k ^ 3 := by ring

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3
