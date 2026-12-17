import Proofs.iterated_growth_bounds_2
import Proofs.soundness_completeness_proof

set_option autoImplicit false

namespace iterated_growth_bounds
open matrix_quadratic_forms NumberField Module

def mv_poly_option_type : Prop :=
  ∀ g, ∃ M₀ B : ℕ, M₀ ≠ 0 ∧ 8 ∣ M₀ ∧ ∀ M, M ≠ 0 → M₀ ∣ M → ∃ A : ℕ, height_bound_property_matrix_quadratic_forms_2 g M fun d => A * d ^ B

theorem approximation_implies_property {G : ℕ → ℕ} (h : elimination_height_bounds.determinant_height_bound_statement G fun n d => G n * d ^ (G n + 1)) : mv_poly_option_type := fun g => by
  obtain ⟨N, c, -, -, hN⟩ := computable_good_parameters_exist
  obtain ⟨triangular_action_conditions, span_generation_transfer, hI, hH⟩ := hN g
  obtain ⟨m, s, k⟩ : ∃ m s : ℕ, ∀ M, M ≠ 0 → N g * m.factorial ∣ M → height_bound_property_matrix_quadratic_forms_2 g M fun d =>
      s * (c g M + 1) * d + ∑ n ∈ Finset.range s, G n * d ^ (G n + 1) :=
    ⟨_, _, fun M M0 hM => divisibility_bound_with_sum h symmetric_matrix_vanishing_condition_holds height_bounded_proportional_point_exists weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3
      (final_conclusion_matrix_quadratic_forms_2 symmetric_matrix_vanishing_condition_holds height_bounded_proportional_point_exists weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3) (even_iff_two_dvd.2 (dvd_trans (by norm_num) span_generation_transfer)) hI M0
      hM (hH M M0 ((dvd_mul_right _ _).trans hM))⟩
  refine ⟨_, ∑ n ∈ Finset.range s, G n + 1, mul_ne_zero triangular_action_conditions m.factorial_ne_zero, span_generation_transfer.mul_right _, fun M M0 hM =>
    ⟨s * (c g M + 1) + ∑ n ∈ Finset.range s, G n, fun L _ _ z => (k M M0 hM L z).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ?_) (add_nonneg zero_le_one
        (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L)))))⟩⟩
  beta_reduce
  rw [add_mul, Finset.sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) _))
    (Finset.sum_le_sum fun n hn => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right finrank_pos
      (Nat.succ_le_succ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn))))

theorem diophantine_property_holds_iterated_growth_bounds : mv_poly_option_type := approximation_implies_property size_product_property

end iterated_growth_bounds
