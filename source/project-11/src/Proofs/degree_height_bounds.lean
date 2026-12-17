import Proofs.combinatorial_weight_encoding
import Proofs.cardinality_index_bounds
import Proofs.diophantine_height_bounds_2
import Proofs.tree_bound_height_formula
import Proofs.power_inequality_lemmas
import Proofs.opaque_relation
import Proofs.polynomial_counting_bound
import Proofs.witt_vector_degree_bound
import Proofs.poly_eval_height_bound
import Proofs.diophantine_height_nonneg
import Proofs.adjoined_root_height_bound

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds
open bounded_height_framework bounded_height_framework.counting_degree_bounds
open _root_.NumberField Polynomial D E
open diophantine_height_bounds (height_bound_for_diophantine_solutions)

section
variable {F : Type} [Field F] [NumberField F]

theorem normalized_log_height_nonneg_number_field_log_height_bounds (x : F) : 0 ≤ diophantine_approximation_height_bounds.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

variable (F) in
theorem log_abs_discriminant_nonneg_diophantine_height_bounds_6 : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem opaque_bound_at_least_one (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F) : 1 ≤ heights_valuations_kahler.height_bound_constant_root_height_bound_homogenization G α β lam := by
  have h₁ : 0 ≤ height_of_poly_over_poly G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normalized_log_height_nonneg_number_field_log_height_bounds _
  have h₂ : 0 ≤ height_of_mv_polynomial lam := Finset.sum_nonneg fun _ _ => normalized_log_height_nonneg_number_field_log_height_bounds _
  unfold heights_valuations_kahler.height_bound_constant_root_height_bound_homogenization
  linarith [normalized_log_height_nonneg_number_field_log_height_bounds α, normalized_log_height_nonneg_number_field_log_height_bounds β, log_abs_discriminant_nonneg_diophantine_height_bounds_6 F]
end

theorem real_exponent_bound {X Y H L S T h : ℝ} {e e' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (h_trace_mem : 0 ≤ Y) (hY : Y ≤ X ^ e)
    (he : e + 2 * k + 2 ≤ e') (hS : S ≤ X ^ k * (1 + H)) (hT : T ≤ Y * (1 + S + L))
    (hh : h ≤ X ^ k * (1 + H + T)) :
    h ≤ X ^ e' * (1 + H + L) := by
  have hX1 : 1 ≤ X := by linarith
  have hk : 1 ≤ X ^ k := one_le_pow₀ hX1
  have hE : 1 ≤ X ^ e := one_le_pow₀ hX1
  have hA : 0 ≤ 1 + H + L := by linarith
  have h₁ : 1 + S + L ≤ 2 * (X ^ k * (1 + H + L)) := by nlinarith
  have h₂ : T ≤ X ^ e * (2 * (X ^ k * (1 + H + L))) :=
    hT.trans ((mul_le_mul_of_nonneg_left h₁ h_trace_mem).trans
        (mul_le_mul_of_nonneg_right hY (by positivity)))
  have h₃ : 1 + H ≤ X ^ e * (X ^ k * (1 + H + L)) :=
    le_trans (by linarith) ((le_mul_of_one_le_left hA hk).trans
        (le_mul_of_one_le_left (by positivity) hE))
  have h₄ : 1 + H + T ≤ X ^ 2 * (X ^ e * (X ^ k * (1 + H + L))) := by
    have h4 : (3 : ℝ) ≤ X ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ X ^ e * (X ^ k * (1 + H + L)) by positivity)
    linarith
  calc h ≤ X ^ k * (X ^ 2 * (X ^ e * (X ^ k * (1 + H + L)))) :=
        hh.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    _ = X ^ (e + 2 * k + 2) * (1 + H + L) := by ring
    _ ≤ X ^ e' * (1 + H + L) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 he) hA

open power_of_two_bounds_2 in
theorem finite_type_bound_predicate_holds (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ)
    (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n)
    (hnk : n ≤ k)
    (hs : s ≤ k) : E.prime_existence_property_approximation_framework ι κ φ n s k (max (exponential_growth_bound_power_of_two_bounds n (auxiliary_bound_diophantine_height_bounds_4 a s n k))
        (ceiling_bound a s n k))
      (ceiling_bound a s n k) :=
  combinatorial_weight_encoding.main_covering_bound_combinatorial_weight_encoding weighted_degree_support.property_holds_weighted_degree_support_2 ι κ φ hι hκ hφ ha hak
      hn hnk hs
    (le_max_left _ _) (le_max_right _ _) fun T fin_prod_embedding nilpotent_approx_bound factorial_degree_bound wf hτ hc hE sp => by
      have h := tree_bound_from_cardinality T fin_prod_embedding _ _ wf hτ hc hE sp
      rw [nilpotent_approx_bound, factorial_degree_bound] at h
      exact h

def auxiliary_bound_one_for_degree (a N d : ℕ) : ℕ :=
  power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds 2 (auxiliary_bound_diophantine_height_bounds_4 (10 * d) 1 2
      (witt_vector_weight_filtrations.large_threshold_bounds_group (degree_bound_function_definition a N d)))
def floor_exp_threshold (a N d : ℕ) : ℕ := ceiling_bound (10 * d) 1 2
    (witt_vector_weight_filtrations.large_threshold_bounds_group (degree_bound_function_definition a N d))

theorem main_bound_established_for_degree (a N d : ℕ) (hd : 1 ≤ d) : number_field_smoothness d (Fin 5) (Fin 2) 2 1
    (heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d)
    (max (max (auxiliary_bound_one_for_degree a N d) (floor_exp_threshold a N d))
        ((10 ^ 4 * degree_bound_function_definition a N d ^ 8 * (floor_exp_threshold a N d + 1)) ^ 2))
    ((floor_exp_threshold a N d + 1 + 1) * degree_bound_function_definition a N d) := by
  have h5 := five_le_total_degree_bound a N d
  have five_d_le_result := five_d_le_total_degree_bound a N d
  have h_log_le_sub_one_2 : heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d ≤ degree_bound_function_definition a N d :=
      le_trans (Nat.le_self_pow (by norm_num) _)
      (number_field_height_witt.shift_map_composition_number_field_height_witt.1 _)
  have h_degree_bound_20 : degree_bound_function_definition a N d ≤ degree_bound_function_definition a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have scaled_k_pow8_eq : 1000 * degree_bound_function_definition a N d ≤ witt_vector_weight_filtrations.large_threshold_bounds_group (degree_bound_function_definition a N d) := by
    unfold witt_vector_weight_filtrations.large_threshold_bounds_group; omega
  have hι : Fintype.card (witt_vector_weight_filtrations.variable_index_type_bounds_group (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (witt_vector_weight_filtrations.auxiliary_index_type_bounds_group (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := finite_type_bound_predicate_holds (witt_vector_weight_filtrations.variable_index_type_bounds_group (Fin 5 × Fin d) Unit 1)
      (witt_vector_weight_filtrations.auxiliary_index_type_bounds_group (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (witt_vector_weight_filtrations.large_threshold_bounds_group (degree_bound_function_definition a N d)) (by omega) (by omega)
        (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := witt_vector_weight_filtrations.main_existence_bound_bounds_group (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1
      (degree_bound_function_definition a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact number_field_height_witt.shift_map_composition_number_field_height_witt.2 d (Fin 5) (Fin 2) 2 1
      (heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

theorem bound_transfer_to_target_predicate {a N d J₀ Q : ℕ} (hO :
    number_field_smoothness d (Fin 5) (Fin 2) 2 1 (heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d) J₀ Q) :
    height_bound_for_diophantine_solutions a N d (cubic_bound_function_definition a N d * (Q + 1) : ℕ) J₀ := by
  intro F _ _ hd G α β lam hD s t hst
  have hX := zero_le_one.trans (opaque_bound_at_least_one G α β lam)
  change diophantine_approximation_height_bounds.ht t ≤ ((cubic_bound_function_definition a N d * (Q + 1) : ℕ) : ℝ) * heights_valuations_kahler.height_bound_constant_root_height_bound_homogenization G α β lam +
      (J₀ : ℝ)
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  have left_kernel_of_one_minus_eps : (0 : ℝ) ≤ ((cubic_bound_function_definition a N d * (Q + 1) : ℕ) : ℝ) * heights_valuations_kahler.height_bound_constant_root_height_bound_homogenization G α β lam :=
    mul_nonneg (Nat.cast_nonneg _) hX
  have j_squared_eq_neg_one : (J₀ : ℝ) ≤ diophantine_approximation_height_bounds.ht t := by linarith
  have hc : ((cubic_bound_function_definition a N d * (Q + 1) : ℕ) : ℝ) * heights_valuations_kahler.height_bound_constant_root_height_bound_homogenization G α β lam < diophantine_approximation_height_bounds.ht t := by
    linarith [Nat.cast_nonneg (α := ℝ) J₀]
  obtain ⟨J, index_type_b_index_type_construction, m0, z, h_index_construction, M, h_period_domain_exists, hbound_2, g_nonzero_tau, hz, hρ, hnx, hγ, omega1_relation, hMk, hp⟩ :=
    establishes_opaque_relation_via_good_constant a N d J₀ Q F hd G α β lam hD s t hst hc j_squared_eq_neg_one
  obtain ⟨p, hpp, σ, h_mem_filter_snd, hkp, -, boolean_component_weight⟩ := hO F hd J z (heights_valuations_kahler.pair_of_polynomials index_type_b_index_type_construction m0) (fun _ => 0)
      (fun _ => heights_valuations_kahler.expanded_degree_bound a N + 1)
    (fun l => h_index_construction * heights_valuations_kahler.weight_vector_root_height_bound_homogenization a l) (fun _ => d * heights_valuations_kahler.expanded_degree_bound a N * h_index_construction) M h_period_domain_exists
        hbound_2 hz hρ
    (fun j _ => ⟨le_trans (successor_leq a N) (leq_root_height_bounds_3 a N d), hnx,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) g_nonzero_tau, hγ⟩)
    omega1_relation hMk
  have hk : heights_valuations_kahler.final_degree_threshold a N < p := lt_of_le_of_lt (leq_root_height_bounds_3 a N d) hkp
  obtain ⟨quadruple_with_auxiliary_type, h_log_height_bound_6, kernel_nonzero⟩ := heights_valuations_kahler.main_result_global_auxiliary_condition a N d
      (heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d) p σ index_type_b_index_type_construction m0 z h_index_construction g_nonzero_tau (lower_bound_two_d_times_f_le_g a N d) fun i => by
    obtain ⟨α', β', h_poly_witness, h_ring_2, prod_ne_zero_x, height_zero_one_bound, hxz, hx, hm, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hp p (σ i) h_mem_filter_snd hkp
    exact heights_valuations_kahler.p_adic_auxiliary_condition_holds a N p hk (index_type_b_index_type_construction.map (MvPolynomial.map (σ i))) (σ i m0)
        (fun l => σ i (z l)) α' β' h_poly_witness h_ring_2 prod_ne_zero_x height_zero_one_bound hxz
      hx hm homogeneous_form_eval_diophantine_approximation_main_2
  exact kernel_nonzero (boolean_component_weight quadruple_with_auxiliary_type h_log_height_bound_6)

theorem divisibility_bound_under_size_hypotheses {X d k : ℕ} (hd : 1 ≤ d) (hX : 30 * d ≤ X) (hk : equiv_structure X 288 (2 * k + 2)) :
    equiv_structure X (3100000000000000 * d) (power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds 2 (auxiliary_bound_diophantine_height_bounds_4 (10 * d) 1 2 k)) ∧
      equiv_structure X (154000000 * d) (ceiling_bound (10 * d) 1 2 k) := by
  have t_pow_bound : 30 ≤ X := by omega
  have h2 : 2 ≤ X := by omega
  have hR : equiv_structure X (527040 * d) (adelic_transcendence_setup.bounding_function_s
      (10 * d) 1 2 k) :=
      (hk.pow _).mono h2 (by omega)
  have hE : equiv_structure X 4608 (power_of_two_bounds_2.power_bound_expression 1 k) := (hk.pow _).mono h2 (by omega)
  have hD := predicate_transfer_with_scaling hd hX hE
  have ho : E.main_result_estimates.exponent_bound_function_definition 2 * 530 = 1198860 := by
    unfold E.main_result_estimates.exponent_bound_function_definition threshold_M_n
    norm_num
  unfold ceiling_bound auxiliary_bound_diophantine_height_bounds_4 bound_formula_diophantine_height_bounds_4 polynomial_growth_bound_diophantine_height_bounds_3 power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds
  rw [show (2 * 1 + 3) * (10 * d) = 50 * d by omega, ho]
  generalize adelic_transcendence_setup.bounding_function_s (10 * d) 1 2 k = R at hR ⊢
  generalize power_of_two_bounds_2.error_bound_expression_power_of_two_bounds (50 * d) 2 (power_of_two_bounds_2.power_bound_expression 1 k) = D at hD ⊢
  have hm := (equiv_structure.const (a := 100) t_pow_bound 2 (by norm_num)).mul (((hR.le_pow_add_one h2).mul (hD.pow 2)).pow 3)
  exact ⟨(((hm.pow 200).mul ((equiv_structure.const (a := 3) t_pow_bound 1 (by norm_num)).pow _)).pow _).mono h2
      (by omega),
    (((hm.pow 12).le_pow_add_one h2).mul hR).mono h2 (by omega)⟩

theorem modified_gamma : galois_prime_series_summability := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨hK, -, hk⟩ := degree_bound_main_result a N d ha hN moller_column_decomposition
  have hc := main_result_9 a N d ha hN moller_column_decomposition
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨left_kernel_of_one_minus_eps, hQ⟩ : equiv_structure _ _ (auxiliary_bound_one_for_degree a N d) ∧ equiv_structure _ _ (floor_exp_threshold a N d) :=
      divisibility_bound_under_size_hypotheses moller_column_decomposition hX ⟨hk⟩
  have h := bound_transfer_to_target_predicate (main_bound_established_for_degree a N d moller_column_decomposition) F hd G α β lam hD s t hst
  rw [cast, ← Nat.cast_pow, ← Nat.cast_pow]
  generalize 15 * a * N * d = X at hK hc hX left_kernel_of_one_minus_eps hQ ⊢
  generalize auxiliary_bound_one_for_degree a N d = J at left_kernel_of_one_minus_eps h
  generalize floor_exp_threshold a N d = Q at hQ h
  generalize degree_bound_function_definition a N d = K at hK h
  have h2 : 2 ≤ X := by omega
  have hK' : equiv_structure X 36 K := ⟨hK⟩
  have hS := (((equiv_structure.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul
      (hQ.le_pow_add_one h2)).pow 2
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
    (zero_le_one.trans (opaque_bound_at_least_one G α β lam))) (Nat.cast_le.2 ?_))
  · exact (((equiv_structure.mk hc).mul ((((hQ.le_pow_add_one h2).le_pow_add_one h2).mul hK').le_pow_add_one h2)).mono h2 (by omega)).le
  · exact max_le (max_le (left_kernel_of_one_minus_eps.mono h2 (by omega)).le (hQ.mono h2 (by omega)).le)
        (hS.mono h2 (by omega)).le

theorem transfer {X Y B H L S T h : ℝ} {e e' f f' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (h_trace_mem : 0 ≤ Y)
    (hY : Y ≤ X ^ e) (hB : B ≤ X ^ f) (he : e + 2 * k + 2 ≤ e') (hf : f + k ≤ f')
    (hS : S ≤ X ^ k * (1 + H))
    (hT : T ≤ Y * (1 + S + L) + B) (hh : h ≤ X ^ k * (1 + H + T)) : h ≤
        X ^ e' * (1 + H + L) + X ^ f' := by
  have h₁ := real_exponent_bound (T := T - B) (h := h - X ^ k * B) hX hH hL h_trace_mem hY he hS (by linarith)
      (by linarith)
  have h₂ : X ^ k * B ≤ X ^ f' :=
    calc X ^ k * B ≤ X ^ k * X ^ f := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = X ^ (f + k) := by ring
      _ ≤ X ^ f' := pow_le_pow_right₀ (by linarith) hf
  linarith

theorem height_bound_squarefree_power_root_instance : height_bound_squarefree_roots := by
  rintro N m d ⟨hN, a, ha, hm⟩ F _ _ hd f hf total_coeff_degree s t hst
  obtain ⟨G, α, β, lam, hD, hS, existence_special_eigenvector⟩ := shift_two_satisfies_height_bound N m a F hN ha hm f hf total_coeff_degree
  have hT := modified_gamma a N d F hd G α β lam hD s t (existence_special_eigenvector s t hst)
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have haN : a * N ≤ m + 1 := by rcases hm with h | h <;> omega
  have hbase : (15 * a * N * d : ℝ) ≤ 15 * (m + 1) * d := by
    have : 15 * a * N * d ≤ 15 * (m + 1) * d := Nat.mul_le_mul_right d (by rw [mul_assoc]; omega)
    exact_mod_cast this
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have h_abs_m_eq : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : 0 ≤ height_of_univariate_polynomial f := Finset.sum_nonneg fun _ _ => normalized_log_height_nonneg_number_field_log_height_bounds _
  have hc : ((m + 2 : ℕ) : ℝ) ≤ (15 * (m + 1) * d : ℝ) ^ 1 := by push_cast; nlinarith
  have hX : (2 : ℝ) ≤ 15 * (m + 1) * d := by nlinarith
  have he : 16 * 10 ^ 7 * d + 2 * 1 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 1 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  refine transfer hX hH (log_abs_discriminant_nonneg_diophantine_height_bounds_6 F) (by positivity)
      (pow_le_pow_left₀ (by positivity) hbase e)
    (pow_le_pow_left₀ (by positivity) hbase g) he hf'
    (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith))) (hT.trans_eq (by ring)) ?_
  exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith [normalized_log_height_nonneg_number_field_log_height_bounds t])
      (one_le_pow₀ (by linarith)))

theorem height_bound_multivariate_ratio_instance : height_bound_multivariate_ratio_diophantine_height_bounds_4_3 := by
  intro N d hN F _ _ hd G hG P hP0 i j hi
  obtain ⟨G', α, β, lam, hD, hS, existence_special_eigenvector⟩ := growth_bound_100_n_plus_1_pow_6 N F hN G hG
  have hT := modified_gamma 1 N d F hd G' α β lam hD
  simp only [Nat.cast_one, mul_one] at hT
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have hH : 0 ≤ height_of_mv_polynomial G := Finset.sum_nonneg fun _ _ => normalized_log_height_nonneg_number_field_log_height_bounds _
  have hL := log_abs_discriminant_nonneg_diophantine_height_bounds_6 F
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have fifteen_n_bound : (15 : ℝ) * N ≤ 15 * N * d := le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast moller_column_decomposition)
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
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith)
        (by linarith)
      (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl le_rfl he hf'
      (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans
          (mul_le_mul_of_nonneg_right hc (by linarith [normalized_log_height_nonneg_number_field_log_height_bounds t])))

end multivariate_polynomial_homogeneous.counting_degree_bounds
