module
public import Proofs.theta_series_analyticity_4

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial

variable {g : ℕ}

private lemma evaluation_at_one_equals_base (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : derivation_rank_kernel_structure g M) : theta_series_zero_linear_term M τ c = generalized_theta_series_gaussian_theta_transformations M 1 τ c := by
  unfold theta_series_zero_linear_term theta_series_with_shift_gaussian_theta_transformations_3 generalized_theta_series_gaussian_theta_transformations
  refine tsum_congr fun n => ?_
  simp [theta_summand_gaussian_theta_transformations_5]
  rfl

private lemma evaluation_constant_mul_polynomial (M : ℕ) (a : ℂ) (Q : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M) :
    generalized_theta_series_gaussian_theta_transformations M (C a * Q) τ c = a * generalized_theta_series_gaussian_theta_transformations M Q τ c := by
  unfold generalized_theta_series_gaussian_theta_transformations
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [theta_summand_gaussian_theta_transformations_5, eval_mul, eval_C, mul_assoc]

private lemma single_matrix_entry_expansion (a b : Fin g) :
    ∑ i, ∑ j, C ((Matrix.single a b (1 : ℂ)) i j) * X i * X j =
      (X a * X b : MvPolynomial (Fin g) ℂ) := by
  simp only [Matrix.single_apply, ite_and, apply_ite C, map_one, map_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

private lemma pair_contribution_formula (p : upper_triangle_indices g) :
    pair_product_from_option (symmetric_single_entry_matrix p) = C (2 * Real.pi * I) * (X p.1.1 * X p.1.2) := by
  simp only [pair_product_from_option, symmetric_single_entry_matrix, Matrix.add_apply, map_add, add_mul,
    Finset.sum_add_distrib, single_matrix_entry_expansion, map_mul, map_ofNat]
  ring

theorem theta_series_analyticity_implies_special_values : implication_prop_b_to_c := by
  intro hreg g M τ c
  refine ⟨evaluation_at_one_equals_base M τ c, fun hτ p => ?_⟩
  have h_sum_elim_eq : (fun t : ℂ => theta_series_zero_linear_term M (τ + t • symmetric_single_entry_matrix p) c) =
      fun t : ℂ => generalized_theta_series_gaussian_theta_transformations M 1 (τ + t • symmetric_single_entry_matrix p) c :=
    funext fun t => evaluation_at_one_equals_base M _ c
  have hd := (hreg g M 1 c).2.2.2 τ hτ (symmetric_single_entry_matrix p)
  have kernel_nonzero : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  unfold theta_derivative_in_modular_direction
  rw [h_sum_elim_eq, hd.deriv, one_mul, pair_contribution_formula, evaluation_constant_mul_polynomial,
    mul_div_cancel_left₀ _ kernel_nonzero]

end bounded_height_framework_2.gaussian_theta_transformations
