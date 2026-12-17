import Proofs.diophantine_height_bounds_5
import Proofs.diophantine_tree_bound
import Proofs.diophantine_height_bounds_2

noncomputable section
namespace bounded_height_framework.counting_degree_bounds
open NumberField Polynomial D E
open diophantine_height_bounds (intermediate_degree_bound_value composed_polynomial_bound height_bound_for_diophantine_solutions tensor_complexity_bound_diophantine_height_bounds_3_2 auxiliary_prop_4_theorem opaque_theorem_9 explicit_upper_bound main_result_37
  shifted_sequence_squarefree_height_bound divisibility_of_hundred_times_shifted_sixth_power)
open diophantine_height_bounds_4 (equiv_structure ht_nonneg_valuation_height_bounds_5 log_discriminant_nonneg_integral_point_heights at_least_one_diophantine_height_bounds_6)

def upper_bound_exponential_bound (a N d : ℕ) : ℕ :=
  power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds 2 (auxiliary_bound_diophantine_height_bounds_4 (10 * d) 1 2 (diophantine_approximation_main_4.scaled_k_pow8 (intermediate_degree_bound_value a N d)))
def upper_bound_linear_bound (a N d : ℕ) : ℕ := ceiling_bound (10 * d) 1 2 (diophantine_approximation_main_4.scaled_k_pow8 (intermediate_degree_bound_value a N d))

theorem bound_with_fin_indices (a N d : ℕ) (hd : 1 ≤ d) : number_field_smoothness d (Fin 5) (Fin 2) 2 1 (bound_scaled_by_degree a N d)
    (max (max (upper_bound_exponential_bound a N d) (upper_bound_linear_bound a N d)) ((10 ^ 4 * intermediate_degree_bound_value a N d ^ 8 * (upper_bound_linear_bound a N d + 1)) ^ 2))
    ((upper_bound_linear_bound a N d + 1 + 1) * intermediate_degree_bound_value a N d) := by
  have h5 := five_le a N d
  have five_d_le_result := five_d_le a N d
  have h_log_le_sub_one_2 : bound_scaled_by_degree a N d ≤ intermediate_degree_bound_value a N d := le_trans (Nat.le_self_pow (by norm_num) _) (oracle_property_combined_degree_bound_relation.1 _)
  have h_degree_bound_41 : intermediate_degree_bound_value a N d ≤ intermediate_degree_bound_value a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have scaled_k_pow8_eq : 1000 * intermediate_degree_bound_value a N d ≤ diophantine_approximation_main_4.scaled_k_pow8 (intermediate_degree_bound_value a N d) := by unfold diophantine_approximation_main_4.scaled_k_pow8; omega
  have hι : Fintype.card (diophantine_approximation_main_4.index_type_v1 (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (diophantine_approximation_main_4.index_type_v2 (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := type_triple_bound (diophantine_approximation_main_4.index_type_v1 (Fin 5 × Fin d) Unit 1) (diophantine_approximation_main_4.index_type_v2 (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (diophantine_approximation_main_4.scaled_k_pow8 (intermediate_degree_bound_value a N d)) (by omega) (by omega) (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := tensor_complexity_bound_diophantine_height_bounds_3_2 (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (intermediate_degree_bound_value a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact oracle_property_combined_degree_bound_relation.2 d (Fin 5) (Fin 2) 2 1 (bound_scaled_by_degree a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

theorem bound_transfer_to_diophantine_height {a N d J₀ Q : ℕ} (hO : number_field_smoothness d (Fin 5) (Fin 2) 2 1 (bound_scaled_by_degree a N d) J₀ Q) :
    height_bound_for_diophantine_solutions a N d (composed_polynomial_bound a N d * (Q + 1) : ℕ) J₀ := by
  intro F _ _ hd G α β lam hD s t hst
  have hX := zero_le_one.trans (at_least_one_diophantine_height_bounds_6 G α β lam)
  change diophantine_approximation_height_bounds.ht t ≤ ((composed_polynomial_bound a N d * (Q + 1) : ℕ) : ℝ) * complexity_measure_root_height_bounds_3 G α β lam + (J₀ : ℝ)
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  have left_kernel_of_one_minus_eps : (0 : ℝ) ≤ ((composed_polynomial_bound a N d * (Q + 1) : ℕ) : ℝ) * complexity_measure_root_height_bounds_3 G α β lam :=
    mul_nonneg (Nat.cast_nonneg _) hX
  have j_squared_eq_neg_one : (J₀ : ℝ) ≤ diophantine_approximation_height_bounds.ht t := by linarith
  have hc : ((composed_polynomial_bound a N d * (Q + 1) : ℕ) : ℝ) * complexity_measure_root_height_bounds_3 G α β lam < diophantine_approximation_height_bounds.ht t := by
    linarith [Nat.cast_nonneg (α := ℝ) J₀]
  obtain ⟨J, index_type_b_index_type_construction, m0, z, h_index_construction, M, h_period_domain_exists, hbound_2, g_nonzero_tau, hz, hρ, hnx, hγ, omega1_relation, hMk, hp⟩ :=
    auxiliary_prop_4_theorem opaque_theorem_9 cubic_bound_satisfies_requirements a N d J₀ Q F hd G α β lam hD s t hst hc j_squared_eq_neg_one
  obtain ⟨p, hpp, σ, h_mem_filter_snd, hkp, -, boolean_component_weight⟩ := hO F hd J z (density_x index_type_b_index_type_construction m0) (fun _ => 0) (fun _ => bound_intermediate a N + 1)
    (fun l => h_index_construction * wt a l) (fun _ => d * bound_intermediate a N * h_index_construction) M h_period_domain_exists hbound_2 hz hρ
    (fun j _ => ⟨le_trans (plus_one_le_root_height_bounds_3 a N) (le_root_height_bounds_3 a N d), hnx,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) g_nonzero_tau, hγ⟩)
    omega1_relation hMk
  have hk : bound_upper_root_height_bounds_3 a N < p := lt_of_le_of_lt (le_root_height_bounds_3 a N d) hkp
  obtain ⟨is_valid_config, h_log_height_bound_17, kernel_nonzero⟩ := multi_ring_hom_criterion_proof a N d (bound_scaled_by_degree a N d) p σ index_type_b_index_type_construction m0 z h_index_construction g_nonzero_tau (two_d_times_le a N d) fun i => by
    obtain ⟨α', β', h_poly_witness, h_ring, prod_ne_zero_3, height_zero_one_bound, hxz, hx, hm, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hp p (σ i) h_mem_filter_snd hkp
    exact p_adic_criterion_hypothesis_root_height_bounds_3_3 a N p hk (index_type_b_index_type_construction.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' h_poly_witness h_ring prod_ne_zero_3 height_zero_one_bound hxz
      hx hm homogeneous_form_eval_diophantine_approximation_main_2
  exact kernel_nonzero (boolean_component_weight is_valid_config h_log_height_bound_17)

theorem dual_bound_conjunction {X d k : ℕ} (hd : 1 ≤ d) (hX : 30 * d ≤ X) (hk : equiv_structure X 288 (2 * k + 2)) :
    equiv_structure X (3100000000000000 * d) (power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds 2 (auxiliary_bound_diophantine_height_bounds_4 (10 * d) 1 2 k)) ∧
      equiv_structure X (154000000 * d) (ceiling_bound (10 * d) 1 2 k) := by
  have t_pow_bound : 30 ≤ X := by omega
  have h2 : 2 ≤ X := by omega
  have hR : equiv_structure X (527040 * d) (adelic_transcendence_setup.tower_exponent_fn (10 * d) 1 2 k) := (hk.pow _).mono h2 (by omega)
  have hE : equiv_structure X 4608 (power_of_two_bounds_2.power_bound_expression 1 k) := (hk.pow _).mono h2 (by omega)
  have hD := diophantine_height_bounds_4.power_bound hd hX hE
  have ho : E.main_result_estimates.exponent_bound_formula_main_result_estimates 2 * 530 = 1198860 := by
    unfold E.main_result_estimates.exponent_bound_formula_main_result_estimates E.threshold_max_approximation_framework
    norm_num
  unfold ceiling_bound auxiliary_bound_diophantine_height_bounds_4 bound_formula_diophantine_height_bounds_4 polynomial_growth_bound_diophantine_height_bounds_3 power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds
  rw [show (2 * 1 + 3) * (10 * d) = 50 * d by omega, ho]
  generalize adelic_transcendence_setup.tower_exponent_fn (10 * d) 1 2 k = R at hR ⊢
  generalize power_of_two_bounds_2.error_bound_expression_power_of_two_bounds (50 * d) 2 (power_of_two_bounds_2.power_bound_expression 1 k) = D at hD ⊢
  have hm := (equiv_structure.const (a := 100) t_pow_bound 2 (by norm_num)).mul (((hR.computable_succ_computable_function_closure_5 h2).mul (hD.pow 2)).pow 3)
  exact ⟨(((hm.pow 200).mul ((equiv_structure.const (a := 3) t_pow_bound 1 (by norm_num)).pow _)).pow _).mono h2 (by omega),
    (((hm.pow 12).computable_succ_computable_function_closure_5 h2).mul hR).mono h2 (by omega)⟩

theorem polynomial_substitution_hom : galois_prime_series_summability := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨hK, -, hk⟩ := explicit_upper_bound a N d ha hN moller_column_decomposition
  have hc := main_result_37 a N d ha hN moller_column_decomposition
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨left_kernel_of_one_minus_eps, hQ⟩ : equiv_structure _ _ (upper_bound_exponential_bound a N d) ∧ equiv_structure _ _ (upper_bound_linear_bound a N d) := dual_bound_conjunction moller_column_decomposition hX ⟨hk⟩
  have h := bound_transfer_to_diophantine_height (bound_with_fin_indices a N d moller_column_decomposition) F hd G α β lam hD s t hst
  rw [cast, ← Nat.cast_pow, ← Nat.cast_pow]
  generalize 15 * a * N * d = X at hK hc hX left_kernel_of_one_minus_eps hQ ⊢
  generalize upper_bound_exponential_bound a N d = J at left_kernel_of_one_minus_eps h
  generalize upper_bound_linear_bound a N d = Q at hQ h
  generalize intermediate_degree_bound_value a N d = K at hK h
  have h2 : 2 ≤ X := by omega
  have hK' : equiv_structure X 36 K := ⟨hK⟩
  have hS := (((equiv_structure.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul (hQ.computable_succ_computable_function_closure_5 h2)).pow 2
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
    (zero_le_one.trans (at_least_one_diophantine_height_bounds_6 G α β lam))) (Nat.cast_le.2 ?_))
  · exact (((equiv_structure.mk hc).mul ((((hQ.computable_succ_computable_function_closure_5 h2).computable_succ_computable_function_closure_5 h2).mul hK').computable_succ_computable_function_closure_5 h2)).mono h2 (by omega)).le
  · exact max_le (max_le (left_kernel_of_one_minus_eps.mono h2 (by omega)).le (hQ.mono h2 (by omega)).le) (hS.mono h2 (by omega)).le

theorem transfer {X Y B H L S T h : ℝ} {e e' f f' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L) (h_trace_mem : 0 ≤ Y)
    (hY : Y ≤ X ^ e) (hB : B ≤ X ^ f) (he : e + 2 * k + 2 ≤ e') (hf : f + k ≤ f') (hS : S ≤ X ^ k * (1 + H))
    (hT : T ≤ Y * (1 + S + L) + B) (hh : h ≤ X ^ k * (1 + H + T)) : h ≤ X ^ e' * (1 + H + L) + X ^ f' := by
  have h₁ := diophantine_height_bounds_4.transfer (T := T - B) (h := h - X ^ k * B) hX hH hL h_trace_mem hY he hS (by linarith) (by linarith)
  have h₂ : X ^ k * B ≤ X ^ f' :=
    calc X ^ k * B ≤ X ^ k * X ^ f := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = X ^ (f + k) := by ring
      _ ≤ X ^ f' := pow_le_pow_right₀ (by linarith) hf
  linarith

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
  have he : 16 * 10 ^ 7 * d + 2 * 1 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 1 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  refine transfer hX hH (log_discriminant_nonneg_integral_point_heights F) (by positivity) (pow_le_pow_left₀ (by positivity) hbase e)
    (pow_le_pow_left₀ (by positivity) hbase g) he hf'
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
  have he : 16 * 10 ^ 7 * d + 2 * 6 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 6 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  generalize (15 : ℝ) * N * d = X at hT fifteen_n_bound ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h_entropy_subadd : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases existence_special_eigenvector P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl le_rfl he hf'
      (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans (mul_le_mul_of_nonneg_right hc (by linarith [ht_nonneg_valuation_height_bounds_5 t])))

end bounded_height_framework.counting_degree_bounds
