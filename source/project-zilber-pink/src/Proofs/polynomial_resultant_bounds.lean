import Proofs.filtration_step_bounds
import Proofs.diophantine_approximation_set

noncomputable section
namespace bounded_height_framework.E.sieve_parameter_context
open entropy_decomposition_determinant

theorem from_bounds_main_implication_chain_2 (model : exists_presentation_x) (trivial_opaque_structure_instance : bundled_ten_property_structure) (st : birational_geometry_bundle_main_implication_chain_2) {T : problem_data} {s : module_map_teichmuller.sieve_parameter_context} {m Q' : ℕ}
    {J t : ℝ} (hyp : local_field_graph_evaluation.lie_submodule_congruence_data T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (h_matrix_eq_4 : ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ t)
    (hT : 10 ^ 6 * ((mem_sup_iff_sub_mul 2000 T.n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ expanded_bound 2000 T.n ≤ J) (nonvanishing_log_representation : Real.log J ≤ t) :
    local_field_graph_evaluation.main_sieve_existence_local_field_graph_evaluation T s m Q' J := by
  obtain ⟨monomial_to_poly⟩ := model
  obtain ⟨A⟩ := nonempty_of_entropy_decomposition_determinant_3 monomial_to_poly
  obtain ⟨d⟩ := nonempty_entropy_decomposition_determinant_5 A
  obtain ⟨-, n0, hQ, h_size_bound_9⟩ := parameter_size_bounds hyp
  have c : (2000 : ℝ) ≤ (2000 : ℕ) := by norm_num
  obtain ⟨s₁, s₂⟩ := st.simple_imp_c trivial_opaque_structure_instance T.n _ _ _ _ J t (diophantine_sieve_construction.diophantine_approximation_bound_diophantine_sieve_construction c hT hK nonvanishing_log_representation).1 hQ h_size_bound_9 h_matrix_eq_4
  obtain ⟨S, num, tower_one_lower_bound, sizes, -⟩ := diophantine_sieve_construction.exists_chain_coefficient_vector d (gaussian_moment_pi_bound.divisibility_at_2000 d) c hT hK nonvanishing_log_representation _ s₁ s₂
  exact tolerance_bound_conclusion trivial_opaque_structure_instance st ⟨num, tower_one_lower_bound, hQ, n0, h_size_bound_9, h_matrix_eq_4, sizes⟩ hyp tol

def def_Q_bound (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * expanded_bound 2000 n ^ 2)

theorem power_le_exp {x : ℝ} {k : ℕ} (hx : 0 < x) (h : 4 * (k : ℝ) ^ 2 ≤ x) : x ^ k ≤ Real.exp x := by
  have height_zero_real : 0 < √x := Real.sqrt_pos.2 hx
  have r1 : 2 * (k : ℝ) ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have r2 : √x * √x = x := Real.mul_self_sqrt hx.le
  have l1 : Real.log √x ≤ √x := (Real.log_le_sub_one_of_pos height_zero_real).trans (by linarith)
  have choice_q_H_pi_bound : Real.log x = 2 * Real.log √x := by rw [Real.log_sqrt hx.le]; ring
  have kappa_injective : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [← Real.exp_log (pow_pos hx k), Real.exp_le_exp, Real.log_pow, choice_q_H_pi_bound]
  nlinarith [mul_le_mul_of_nonneg_left l1 kappa_injective, mul_le_mul_of_nonneg_right r1 height_zero_real.le]

theorem via_Q_bound (model : exists_presentation_x) (trivial_opaque_structure_instance : bundled_ten_property_structure) (st : birational_geometry_bundle_main_implication_chain_2) {T : problem_data} {s : module_map_teichmuller.sieve_parameter_context}
    {m Q' : ℕ} {J : ℝ} (hyp : local_field_graph_evaluation.lie_submodule_congruence_data T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (left_kernel_of_one_minus_eps : (def_Q_bound T.n m : ℝ) ≤ J) :
    local_field_graph_evaluation.main_sieve_existence_local_field_graph_evaluation T s m Q' J := by
  obtain ⟨-, -, hQ, h_size_bound_9⟩ := parameter_size_bounds hyp
  have matrix_right_inverse : 1 ≤ expanded_bound 2000 T.n := by unfold expanded_bound; omega
  have mQ : mem_sup_iff_sub_mul 2000 T.n + 1 ≤ 21 * (100 * m ^ 3) := by unfold mem_sup_iff_sub_mul; omega
  unfold def_Q_bound at left_kernel_of_one_minus_eps
  rw [Nat.cast_pow] at left_kernel_of_one_minus_eps
  have hundred_le_m_cubed : (100 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast hQ
  have threshold_bound_6 : (mem_sup_iff_sub_mul 2000 T.n : ℝ) + 1 ≤ 21 * ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast mQ
  set Q : ℝ := ((100 * m ^ 3 : ℕ) : ℝ)
  have bad_prime_condition : (1 : ℝ) ≤ Q := by linarith
  have eisenstein_lambert_series : 0 < J := (pow_pos (by linarith) _).trans_le left_kernel_of_one_minus_eps
  have quadratic_exponent_expr : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have k1' : (1 : ℝ) ≤ (expanded_bound 2000 T.n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast matrix_right_inverse)
  have expanded_bound_sq_le_log : 200 * (expanded_bound 2000 T.n : ℝ) ^ 2 ≤ Real.log J := by
    have := Real.log_le_log (pow_pos (by linarith) _) left_kernel_of_one_minus_eps
    rw [Real.log_pow] at this
    push_cast at this
    nlinarith
  refine from_bounds_main_implication_chain_2 model trivial_opaque_structure_instance st (t := max (Q ^ 200) (Real.log J)) hyp tol (le_max_left _ _)
    (le_trans ?_ (le_max_left _ _)) ?_ (le_max_right _ _)
  · calc 10 ^ 6 * ((mem_sup_iff_sub_mul 2000 T.n : ℝ) + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 := by
          have h₁ : (10 : ℝ) ^ 6 ≤ Q ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hundred_le_m_cubed 3)
          have h₂ : (mem_sup_iff_sub_mul 2000 T.n : ℝ) + 1 ≤ Q * Q := by nlinarith
          gcongr
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := pow_le_pow_right₀ bad_prime_condition (by norm_num)
  · rcases le_total (Real.log J) (Q ^ 200) with h | h
    · rw [max_eq_left h, ← pow_mul]
      exact (pow_le_pow_right₀ bad_prime_condition (Nat.mul_le_mul_left 200 (Nat.le_self_pow two_ne_zero _))).trans left_kernel_of_one_minus_eps
    · rw [max_eq_right h]
      exact (power_le_exp (by linarith) (by linarith)).trans_eq (Real.exp_log eisenstein_lambert_series)

end bounded_height_framework.E.sieve_parameter_context
