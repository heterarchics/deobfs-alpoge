import Proofs.diophantine_height_bounds_3
import Proofs.power_bound_inequalities_2
import Proofs.uniform_bound_divisibility
import Proofs.power_of_two_sieve_bound
import Proofs.diophantine_approximation_5
import Proofs.tensor_complexity_bound
import Proofs.log_factorial_resultant_bound
import Proofs.diagonalization_property
import Proofs.diophantine_degree_bounds
import Proofs.binomial_coefficient_bound
import Proofs.poly_eval_squarefree_height
import Proofs.diophantine_height_bounds_6
import Proofs.oracle_degree_bound_2
import Proofs.cubic_bound_height
import Proofs.witt_vector_norm_filtration
import Proofs.root_height_computability

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds_4
open NumberField Polynomial D E diophantine_height_bounds

def auxiliary_bound_gaussian_theta_transformations (a N d : ℕ) : ℕ := power_of_two_bounds_2.bounding_function_f (power_of_two_bounds_2.scaled_argument_function power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds) (10 * d) 1 2
  (diophantine_approximation_main_4.scaled_k_pow8 (intermediate_degree_bound_value a N d))

theorem bound_with_fin_indices (a N d : ℕ) (hd : 1 ≤ d) : number_field_smoothness d (Fin 5) (Fin 2) 2 1 (bound_scaled_by_degree a N d)
    (max (auxiliary_bound_gaussian_theta_transformations a N d) ((10 ^ 4 * intermediate_degree_bound_value a N d ^ 8 * (auxiliary_bound_gaussian_theta_transformations a N d + 1)) ^ 2))
    ((auxiliary_bound_gaussian_theta_transformations a N d + 1 + 1) * intermediate_degree_bound_value a N d) := by
  have formally_smooth_or_vanishing_implies_prime_property := power_of_two_bounds_2.trivial_implication_wrapper weighted_degree_support.property_holds_weighted_degree_support_2 _ (power_of_two_bounds_2.implies_bounded_complexity_main @power_of_two_bounds_2.theorem_power_of_two_bounds _
    (power_of_two_bounds_2.double_implication_to_main_goal_proved power_of_two_bounds_2.threshold_existence_proof (power_of_two_bounds_2.main_hypothesis_implies_combinatorial_existence @E.main_result_estimates.opaque_main_approximation_hypothesis)))
  have h5 := five_le a N d
  have five_d_le_result := five_d_le a N d
  have h_log_le_sub_one_2 : bound_scaled_by_degree a N d ≤ intermediate_degree_bound_value a N d := le_trans (Nat.le_self_pow (by norm_num) _) (oracle_property_combined_degree_bound_relation.1 _)
  have h_degree_bound_41 : intermediate_degree_bound_value a N d ≤ intermediate_degree_bound_value a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have scaled_k_pow8_eq : 1000 * intermediate_degree_bound_value a N d ≤ diophantine_approximation_main_4.scaled_k_pow8 (intermediate_degree_bound_value a N d) := by unfold diophantine_approximation_main_4.scaled_k_pow8; omega
  have hι : Fintype.card (diophantine_approximation_main_4.index_type_v1 (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (diophantine_approximation_main_4.index_type_v2 (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := formally_smooth_or_vanishing_implies_prime_property (diophantine_approximation_main_4.index_type_v1 (Fin 5 × Fin d) Unit 1) (diophantine_approximation_main_4.index_type_v2 (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (diophantine_approximation_main_4.scaled_k_pow8 (intermediate_degree_bound_value a N d)) (by omega) (by omega) (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := tensor_complexity_bound_diophantine_height_bounds_3_2 (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (intermediate_degree_bound_value a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact oracle_property_combined_degree_bound_relation.2 d (Fin 5) (Fin 2) 2 1 (bound_scaled_by_degree a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

section
variable {F : Type} [Field F] [NumberField F]

theorem ht_nonneg_valuation_height_bounds_5 (x : F) : 0 ≤ diophantine_approximation_height_bounds.ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

variable (F) in
theorem log_discriminant_nonneg_integral_point_heights : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem at_least_one_diophantine_height_bounds_6 (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F) : 1 ≤ complexity_measure_root_height_bounds_3 G α β lam := by
  have h₁ : 0 ≤ polynomial_in_X_height G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_valuation_height_bounds_5 _
  have h₂ : 0 ≤ height_of_mv_polynomial lam := Finset.sum_nonneg fun _ _ => ht_nonneg_valuation_height_bounds_5 _
  unfold complexity_measure_root_height_bounds_3
  linarith [ht_nonneg_valuation_height_bounds_5 α, ht_nonneg_valuation_height_bounds_5 β, log_discriminant_nonneg_integral_point_heights F]
end

theorem main_reduction_property_succ : main_reduction_property_root_height_bounds_3 fun a N d => composed_polynomial_bound a N d + 1 := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hlt
  have h1 := at_least_one_diophantine_height_bounds_6 G α β lam
  change (((composed_polynomial_bound a N d + 1) * (J₀ + Q + 1) : ℕ) : ℝ) * complexity_measure_root_height_bounds_3 G α β lam < _ at hlt
  refine auxiliary_prop_4_theorem opaque_theorem_9 cubic_bound_satisfies_requirements a N d J₀ Q F hd G α β lam hD s t hst
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul (by omega) (by omega))) (by linarith)) hlt)
    (le_trans ?_ hlt.le)
  refine le_trans (Nat.cast_le.2 ?_) (le_mul_of_one_le_right (Nat.cast_nonneg _) h1)
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem polynomial_substitution_hom : galois_prime_series_summability := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  refine (height_bound_unfold main_reduction_property_succ p_adic_criterion_hypothesis_root_height_bounds_3_3 multi_ring_hom_criterion_proof (bound_with_fin_indices a N d moller_column_decomposition) F hd G α β lam hD s t hst).trans
    (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (at_least_one_diophantine_height_bounds_6 G α β lam)))
  obtain ⟨hK, -, hk⟩ := explicit_upper_bound a N d ha hN moller_column_decomposition
  have hc := main_result_37 a N d ha hN moller_column_decomposition
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  rw [cast, ← Nat.cast_pow, Nat.cast_le]
  have hT : equiv_structure _ _ (auxiliary_bound_gaussian_theta_transformations a N d) := ramsey_type_bound moller_column_decomposition hX ⟨hk⟩
  generalize 15 * a * N * d = X at hK hc hX hT ⊢
  generalize auxiliary_bound_gaussian_theta_transformations a N d = T at hT ⊢
  generalize intermediate_degree_bound_value a N d = K at hK ⊢
  have h2 : 2 ≤ X := by omega
  have hK' : equiv_structure X 36 K := ⟨hK⟩
  have left_kernel_of_one_minus_eps := (((equiv_structure.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul (hT.computable_succ_computable_function_closure_5 h2)).pow 2
  have hmax : equiv_structure X (6300000000000000 * d) (max T ((10 ^ 4 * K ^ 8 * (T + 1)) ^ 2)) :=
    ⟨max_le (hT.mono h2 (by omega)).le (left_kernel_of_one_minus_eps.mono h2 (by omega)).le⟩
  have hQ : equiv_structure X (6300000000000000 * d) ((T + 1 + 1) * K) := (((hT.computable_succ_computable_function_closure_5 h2).computable_succ_computable_function_closure_5 h2).mul hK').mono h2 (by omega)
  exact ((((equiv_structure.mk hc).computable_succ_computable_function_closure_5 h2).mul ((hmax.add h2 hQ).computable_succ_computable_function_closure_5 h2)).mono h2 (by omega)).le

theorem transfer {X Y H L S T h : ℝ} {e e' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L) (h_trace_mem : 0 ≤ Y) (hY : Y ≤ X ^ e)
    (he : e + 2 * k + 2 ≤ e') (hS : S ≤ X ^ k * (1 + H)) (hT : T ≤ Y * (1 + S + L)) (hh : h ≤ X ^ k * (1 + H + T)) :
    h ≤ X ^ e' * (1 + H + L) := by
  have hX1 : 1 ≤ X := by linarith
  have hk : 1 ≤ X ^ k := one_le_pow₀ hX1
  have hE : 1 ≤ X ^ e := one_le_pow₀ hX1
  have hA : 0 ≤ 1 + H + L := by linarith
  have h₁ : 1 + S + L ≤ 2 * (X ^ k * (1 + H + L)) := by nlinarith
  have h₂ : T ≤ X ^ e * (2 * (X ^ k * (1 + H + L))) :=
    hT.trans ((mul_le_mul_of_nonneg_left h₁ h_trace_mem).trans (mul_le_mul_of_nonneg_right hY (by positivity)))
  have h₃ : 1 + H ≤ X ^ e * (X ^ k * (1 + H + L)) :=
    le_trans (by linarith) ((le_mul_of_one_le_left hA hk).trans (le_mul_of_one_le_left (by positivity) hE))
  have h₄ : 1 + H + T ≤ X ^ 2 * (X ^ e * (X ^ k * (1 + H + L))) := by
    have h4 : (3 : ℝ) ≤ X ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ X ^ e * (X ^ k * (1 + H + L)) by positivity)
    linarith
  calc h ≤ X ^ k * (X ^ 2 * (X ^ e * (X ^ k * (1 + H + L)))) := hh.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    _ = X ^ (e + 2 * k + 2) * (1 + H + L) := by ring
    _ ≤ X ^ e' * (1 + H + L) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 he) hA

theorem uniform_power_point_bound_exists_diophantine_height_bounds_6 : height_bound_squarefree_roots := by
  rintro N m d ⟨hN, a, ha, hm⟩ F _ _ hd f hf total_coeff_degree s t hst
  obtain ⟨G, α, β, lam, hD, hS, existence_special_eigenvector⟩ := shifted_sequence_squarefree_height_bound N m a F hN ha hm f hf total_coeff_degree
  have hT := polynomial_substitution_hom a N d F hd G α β lam hD s t (existence_special_eigenvector s t hst)
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have haN : a * N ≤ m + 1 := by rcases hm with h | h <;> omega
  have hbase : (15 * a * N * d : ℝ) ≤ 15 * (m + 1) * d := by
    have : 15 * a * N * d ≤ 15 * (m + 1) * d := Nat.mul_le_mul_right d (by rw [mul_assoc]; omega)
    exact_mod_cast this
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have h_abs_m_eq : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : 0 ≤ height_of_univariate_polynomial f := Finset.sum_nonneg fun _ _ => ht_nonneg_valuation_height_bounds_5 _
  have hc : ((m + 2 : ℕ) : ℝ) ≤ (15 * (m + 1) * d : ℝ) ^ 1 := by push_cast; nlinarith
  have hX : (2 : ℝ) ≤ 15 * (m + 1) * d := by nlinarith
  have he : 7 * 10 ^ 15 * d + 2 * 1 + 2 ≤ 10 ^ 16 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 16 * d = e' at he ⊢
  refine transfer hX hH (log_discriminant_nonneg_integral_point_heights F) (by positivity) (pow_le_pow_left₀ (by positivity) hbase e) he
    (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith))) (hT.trans_eq (by ring)) ?_
  exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith [ht_nonneg_valuation_height_bounds_5 t]) (one_le_pow₀ (by linarith)))

theorem height_bound_multivariate_ratio_diophantine_height_bounds_6 : height_bound_multivariate_ratio_statement := by
  intro N d hN F _ _ hd G hG P hP0 i j hi
  obtain ⟨G', α, β, lam, hD, hS, existence_special_eigenvector⟩ := divisibility_of_hundred_times_shifted_sixth_power N F hN G hG
  have hT := polynomial_substitution_hom 1 N d F hd G' α β lam hD
  simp only [Nat.cast_one, mul_one] at hT
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have hH : 0 ≤ height_of_mv_polynomial G := Finset.sum_nonneg fun _ _ => ht_nonneg_valuation_height_bounds_5 _
  have hL := log_discriminant_nonneg_integral_point_heights F
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have fifteen_n_bound : (15 : ℝ) * N ≤ 15 * N * d := le_mul_of_one_le_right (by positivity) (by exact_mod_cast moller_column_decomposition)
  have he : 7 * 10 ^ 15 * d + 2 * 6 + 2 ≤ 10 ^ 16 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 16 * d = e' at he ⊢
  generalize (15 : ℝ) * N * d = X at hT fifteen_n_bound ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h_entropy_subadd : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases existence_special_eigenvector P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl he (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans (mul_le_mul_of_nonneg_right hc (by linarith [ht_nonneg_valuation_height_bounds_5 t])))

end bounded_height_framework.diophantine_height_bounds_4
