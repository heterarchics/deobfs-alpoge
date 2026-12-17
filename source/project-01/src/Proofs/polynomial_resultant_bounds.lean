import Proofs.filtration_step_bounds
import Proofs.diophantine_approximation_set

noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant

theorem from_bounds_main_implication_chain_2 (model : exists_presentation_x) (trivial_opaque_structure_instance : bundled_ten_property_structure) (st : birational_geometry_bundle_valuation_extension_main_theorems) {T : problem_data} {s : module_map_teichmuller.ultrafilter_limit_structure_reduction_valuation_roth} {m Q' : ℕ}
    {J t : ℝ} (hyp : local_field_graph_evaluation.valid_induction_hypothesis T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (h_matrix_eq_5 : ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ t)
    (hT : 10 ^ 6 * ((threshold_max_approximation_framework 2000 T.n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ expanded_bound 2000 T.n ≤ J) (nonvanishing_log_representation : Real.log J ≤ t) :
    local_field_graph_evaluation.main_sieve_existence_local_field_graph_evaluation T s m Q' J := by
  obtain ⟨equiv_fin_to_finsupp⟩ := model
  obtain ⟨A⟩ := opaque_nonempty_from_m equiv_fin_to_finsupp
  obtain ⟨d⟩ := nonempty_of_type_A A
  obtain ⟨-, n0, hQ, h_size_bound_8⟩ := parameter_size_bounds hyp
  have c : (2000 : ℝ) ≤ (2000 : ℕ) := by norm_num
  obtain ⟨s₁, s₂⟩ := st.simple_imp_c trivial_opaque_structure_instance T.n _ _ _ _ J t (diophantine_sieve_construction.diophantine_main_implication c hT hK nonvanishing_log_representation).1 hQ h_size_bound_8 h_matrix_eq_5
  obtain ⟨S, num, sigma_tendsto_at_top, sizes, -⟩ := diophantine_sieve_construction.exists_set_with_prescribed_sizes d (gaussian_moment_pi_bound.divisibility_at_2000 d) c hT hK nonvanishing_log_representation _ s₁ s₂
  exact tolerance_bound_conclusion trivial_opaque_structure_instance st ⟨num, sigma_tendsto_at_top, hQ, n0, h_size_bound_8, h_matrix_eq_5, sizes⟩ hyp tol

def def_Q_bound (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * expanded_bound 2000 n ^ 2)

theorem power_le_exp {x : ℝ} {k : ℕ} (hx : 0 < x) (h : 4 * (k : ℝ) ^ 2 ≤ x) : x ^ k ≤ Real.exp x := by
  have poly_f : 0 < √x := Real.sqrt_pos.2 hx
  have r1 : 2 * (k : ℝ) ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have r2 : √x * √x = x := Real.mul_self_sqrt hx.le
  have l1 : Real.log √x ≤ √x := (Real.log_le_sub_one_of_pos poly_f).trans (by linarith)
  have sum_type_cardinality_bound : Real.log x = 2 * Real.log √x := by rw [Real.log_sqrt hx.le]; ring
  have var_index_eq : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [← Real.exp_log (pow_pos hx k), Real.exp_le_exp, Real.log_pow, sum_type_cardinality_bound]
  nlinarith [mul_le_mul_of_nonneg_left l1 var_index_eq, mul_le_mul_of_nonneg_right r1 poly_f.le]

theorem via_Q_bound (model : exists_presentation_x) (trivial_opaque_structure_instance : bundled_ten_property_structure) (st : birational_geometry_bundle_valuation_extension_main_theorems) {T : problem_data} {s : module_map_teichmuller.ultrafilter_limit_structure_reduction_valuation_roth}
    {m Q' : ℕ} {J : ℝ} (hyp : local_field_graph_evaluation.valid_induction_hypothesis T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (left_kernel_of_one_minus_eps : (def_Q_bound T.n m : ℝ) ≤ J) :
    local_field_graph_evaluation.main_sieve_existence_local_field_graph_evaluation T s m Q' J := by
  obtain ⟨-, -, hQ, h_size_bound_8⟩ := parameter_size_bounds hyp
  have nat_index_eq : 1 ≤ expanded_bound 2000 T.n := by unfold expanded_bound; omega
  have mQ : threshold_max_approximation_framework 2000 T.n + 1 ≤ 21 * (100 * m ^ 3) := by unfold threshold_max_approximation_framework; omega
  unfold def_Q_bound at left_kernel_of_one_minus_eps
  rw [Nat.cast_pow] at left_kernel_of_one_minus_eps
  have hundred_le_m_cubed : (100 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast hQ
  have threshold_bound_5 : (threshold_max_approximation_framework 2000 T.n : ℝ) + 1 ≤ 21 * ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast mQ
  set Q : ℝ := ((100 * m ^ 3 : ℕ) : ℝ)
  have product_manifold_block_decomposition : (1 : ℝ) ≤ Q := by linarith
  have eisenstein_lambert_series : 0 < J := (pow_pos (by linarith) _).trans_le left_kernel_of_one_minus_eps
  have quadratic_exponent_expr : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have k1' : (1 : ℝ) ≤ (expanded_bound 2000 T.n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast nat_index_eq)
  have expanded_bound_sq_le_log : 200 * (expanded_bound 2000 T.n : ℝ) ^ 2 ≤ Real.log J := by
    have := Real.log_le_log (pow_pos (by linarith) _) left_kernel_of_one_minus_eps
    rw [Real.log_pow] at this
    push_cast at this
    nlinarith
  refine from_bounds_main_implication_chain_2 model trivial_opaque_structure_instance st (t := max (Q ^ 200) (Real.log J)) hyp tol (le_max_left _ _)
    (le_trans ?_ (le_max_left _ _)) ?_ (le_max_right _ _)
  · calc 10 ^ 6 * ((threshold_max_approximation_framework 2000 T.n : ℝ) + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 := by
          have h₁ : (10 : ℝ) ^ 6 ≤ Q ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hundred_le_m_cubed 3)
          have h₂ : (threshold_max_approximation_framework 2000 T.n : ℝ) + 1 ≤ Q * Q := by nlinarith
          gcongr
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := pow_le_pow_right₀ product_manifold_block_decomposition (by norm_num)
  · rcases le_total (Real.log J) (Q ^ 200) with h | h
    · rw [max_eq_left h, ← pow_mul]
      exact (pow_le_pow_right₀ product_manifold_block_decomposition (Nat.mul_le_mul_left 200 (Nat.le_self_pow two_ne_zero _))).trans left_kernel_of_one_minus_eps
    · rw [max_eq_right h]
      exact (power_le_exp (by linarith) (by linarith)).trans_eq (Real.exp_log eisenstein_lambert_series)

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
