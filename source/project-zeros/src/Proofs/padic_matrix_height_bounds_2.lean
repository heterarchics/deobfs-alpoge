module
public import Proofs.sieve_mass_height_bound
public import Proofs.padic_matrix_height_bounds
import Proofs.permutation_matrix_submodule_eval

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.padic_matrix_height_bounds
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k)

abbrev matrix_succ_pred_embedding (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) ℤ := bidiagonal_matrix 1 0 e

theorem eval_at_zero_eq_coeff (e : ℕ) : matrix_map_int_to_ring ℚ (matrix_succ_pred_embedding e) = bidiagonal_matrix 1 0 e := by
  ext
  simp [matrix_map_int_to_ring, matrix_succ_pred_embedding, bidiagonal_matrix, apply_ite]

theorem fin_succ_mul_embedding_eq_one (e : ℕ) : indicator_matrix_entropy_decomposition_determinant_3 ℤ (Fin.succ : Fin e → Fin (e + 1)) * matrix_succ_pred_embedding e = 1 := by
  ext
  simp [indicator_matrix_mul_submatrix_entropy_decomposition_determinant_3, matrix_succ_pred_embedding, bidiagonal_matrix, Matrix.one_apply, Fin.ext_iff]

theorem eval_recurrence_step (h₀ : E.twisted_all_steps_in_complement (0, 1)) (e : ℕ) :
    psi_bot_comap (ev 0 (e + 1)) (E.step_infimum_submodule (e + 1)) = g_S_bound (matrix_succ_pred_embedding e) (E.step_infimum_submodule e) := by
  have hoff : E.twisted_all_steps_in_complement (0, -1) := ⟨by simp, fun v => by simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def] using h₀.2 v⟩
  have hbot := matrix_step_filtration_foundations.submodule_orthogonal_complement_eq_map (M := A.M) (p := ((0 : ℚ), (1 : ℚ))) (by simp) e
  simp only [neg_zero] at hbot
  simp only [psi_bot_comap, g_S_bound, ev_eq, Int.cast_zero, hbot, eval_at_zero_eq_coeff]
  rw [← matrix_step_filtration_foundations.matrix_step_function_data_structure.distance_increment_step_pair (D := E.tomatrix_step_function_data_structure) hoff e, matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, inf_comm]

theorem degree_bound_after_transform {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.sub_module_closure_inductive S) :
    d.deg (g_S_bound (matrix_succ_pred_embedding e) S) ≤ d.deg S + 2 * entropy_bound_m (2 * e + 1) := by
  set p : Matrix (Fin e) (Fin (e + 1)) ℤ := indicator_matrix_entropy_decomposition_determinant_3 ℤ Fin.succ
  have hT : A.sub_module_closure_inductive (g_S_bound (matrix_succ_pred_embedding e) S) := good_closed_under_matrix_map _ hS
  have h_rk_apply : g_S_bound p (g_S_bound (matrix_succ_pred_embedding e) S) = S := by
    rw [g_S_bound, g_S_bound, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, integer_matrix_map_preserves_inverse ℚ (fin_succ_mul_embedding_eq_one e), matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
  have hnorm : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ p) 1 := fun i j => by
    simp [matrix_map_int_to_ring, p, indicator_matrix_entropy_decomposition_determinant_3]
    split_ifs <;> simp
  have boolean_component_weight := d.height_upper_bound_height_and_prime_bounds hT one_pos hnorm
  rw [d.height_coe_integer_matrix hT] at boolean_component_weight
  simp [entropy_structure.lub_value, h_rk_apply, show e + 1 + e = 2 * e + 1 by ring] at boolean_component_weight
  have h_measure_bound_3 : 0 ≤ A.delta_i p (g_S_bound (matrix_succ_pred_embedding e) S) := by simp [eq_toReal (d.summable _ _ hT)]
  linarith [d.nonpos _ (good_closed_under_integer_matrix p hT)]

theorem evaluation_bound_padic_matrix_height_bounds {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.sub_module_closure_inductive S) : d.lub_value S (ev 0 e) ≤ 2 * entropy_bound_m (e + 1) := by
  have hnorm : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (ev 0 e)) 1 := fun k i => by
    simp [matrix_map_int_to_ring, ev_eq_pow, abs_pow, pow_le_one₀]
  simpa [d.height_coe_integer_matrix hS] using d.height_upper_bound_height_and_prime_bounds hS one_pos hnorm

theorem degree_drop_bound_padic_matrix_height_bounds (h₀ : E.twisted_all_steps_in_complement (0, 1)) (e : ℕ) : A.delta_i (ev 0 (e + 1)) (E.step_infimum_submodule (e + 1)) ≤
    d.deg (E.step_infimum_submodule e) - d.deg (E.step_infimum_submodule (e + 1)) + 4 * entropy_bound_m (2 * e + 2) := by
  have hW := field_element_membership E.tomatrix_step_function_data_structure E.fin
  have existence_of_differentiable_determinant_function := eval_recurrence_step E h₀ e ▸ degree_bound_after_transform d (hW e)
  have boolean_component_weight := evaluation_bound_padic_matrix_height_bounds d (hW (e + 1))
  unfold entropy_structure.lub_value at boolean_component_weight
  linarith [d.nonpos _ (good_closed_under_matrix_map (matrix_map_int_to_ring ℚ (ev 0 (e + 1))) (hW (e + 1))),
    entropy_bound_m_is_monotone (show e + 1 + 1 ≤ 2 * e + 2 by omega), entropy_bound_m_is_monotone (show 2 * e + 1 ≤ 2 * e + 2 by omega)]

theorem H_at_least_one (hR : 1 ≤ E.total_rank_sum) : 1 ≤ E.H := by
  obtain ⟨v⟩ : Nonempty (Fin k) := by
    by_contra hk
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, not_nonempty_iff.1 hk] at hR
  by_contra hH
  have hz : E.parameterized_level_map v = 0 := by
    ext i j
    have h := Finset.sup_le_iff.1 (E.bound v) (i, j) (Finset.mem_univ _)
    simp only [Matrix.zero_apply] at h ⊢
    omega
  simpa [hz] using E.one v

theorem real_inequality_bound_log_real_inequality_bounds {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * entropy_bound_m (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have one_le_h : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h_poly_ineq_5 : (2 : ℝ) * (4 * R) ≤ (2 * H * R) ^ 3 := by
    have h := one_le_mul_of_one_le_of_one_le one_le_h hR1
    nlinarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ R) one_le_h,
      mul_le_mul h h zero_le_one (by positivity)]
  have nonvanishing_log_representation := Real.log_le_log (by positivity) h_poly_ineq_5
  simp only [entropy_bound_m, Real.log_pow] at nonvanishing_log_representation ⊢
  push_cast at nonvanishing_log_representation ⊢
  nlinarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)]

def ratio_P_n_Nprime (ℓ : Nat.Primes) : ℝ := ∑ e ∈ Finset.range (2 * E.total_rank_sum), A.local_relative_measure ℓ (ev 0 (e + 1)) (E.step_infimum_submodule (e + 1))

theorem local_term_nonneg_padic_matrix_height_bounds (ℓ : Nat.Primes) : 0 ≤ ratio_P_n_Nprime E ℓ :=
  Finset.sum_nonneg fun _ _ => by simp [eq_measure_toReal]

theorem sum_log_primes_bound_padic_matrix_height_bounds (h₀ : E.twisted_all_steps_in_complement (0, 1)) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, ratio_P_n_Nprime E ℓ * Real.log ℓ ≤ -d.deg (E.step_infimum_submodule (2 * E.total_rank_sum)) + 2 * E.total_rank_sum * (4 * entropy_bound_m (4 * E.total_rank_sum)) := by
  have hW := field_element_membership E.tomatrix_step_function_data_structure E.fin
  simp only [ratio_P_n_Nprime, mul_comm _ (Real.log _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum
    (g := fun e => d.deg (E.step_infimum_submodule e) - d.deg (E.step_infimum_submodule (e + 1)) + 4 * entropy_bound_m (4 * E.total_rank_sum)) fun e he => ?_).trans ?_
  · have h := degree_drop_bound_padic_matrix_height_bounds d E h₀ e
    unfold matroid_structure_entropy_decomposition_determinant_3.delta_i at h
    linarith [(summable_log_primes_times (d.summable (ev 0 (e + 1)) _ (hW (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (by simp [eq_measure_toReal]),
      entropy_bound_m_is_monotone (show 2 * e + 2 ≤ 4 * E.total_rank_sum by simp at he; omega)]
  · rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun e => d.deg (E.step_infimum_submodule e)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith [d.nonpos _ (hW 0)]

theorem sum_log_primes_refined_bound {C₀ C : ℝ} (hC₀ : d.sieve_decomposition_property C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.twisted_all_steps_in_complement (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, ratio_P_n_Nprime E ℓ * Real.log ℓ ≤ ∑ v, d.D (E.z v) + C * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum) := by
  rcases Nat.eq_zero_or_pos E.total_rank_sum with hR | hR
  · simp [ratio_P_n_Nprime, hR, Finset.sum_nonneg fun v _ => d.nonneg_D_when_N_zero (E.fin v)]
  have hH := H_at_least_one E hR
  have hL : 0 ≤ Real.log (2 * E.H * E.total_rank_sum) := Real.log_nonneg (by norm_cast; nlinarith)
  have ideal_restriction_norm_bound := (hC₀ E (2 * E.total_rank_sum) (by omega) hR).1
  rw [Finset.sum_neg_distrib] at ideal_restriction_norm_bound
  nlinarith [sum_log_primes_bound_padic_matrix_height_bounds d E h₀ s, real_inequality_bound_log_real_inequality_bounds hR hH,
    mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.total_rank_sum : ℝ)) hL)]

end entropy_decomposition_determinant.padic_matrix_height_bounds
