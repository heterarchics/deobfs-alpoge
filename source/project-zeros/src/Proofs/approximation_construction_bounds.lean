module

public import Proofs.sieve_equidistribution_estimate
public import Proofs.approximate_linear_combination
public import Proofs.pairwise_independence_sum
public import Proofs.cone_algebra_closure
public import Proofs.rational_approx_predicate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}


private theorem zero_mul_binomial_matrix_identity {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : binomial_power_matrix (0 : R) Z = Z := by
  have h : binomial_lower_triangular_matrix r (0 : R) = 1 := by
    ext i l
    simp only [binomial_lower_triangular_matrix, Matrix.one_apply]
    by_cases zero_set_degree_bound_degree_bounds_and_linear_dependence : i = l
    · subst zero_set_degree_bound_degree_bounds_and_linear_dependence; simp
    · simp only [zero_set_degree_bound_degree_bounds_and_linear_dependence, ite_false]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne zero_set_degree_bound_degree_bounds_and_linear_dependence) with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
  simp only [binomial_power_matrix, h, Matrix.one_mulVec]

private theorem core_evaluation_product (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, decreasing_truncated_sequence_prop n (a' α)) {E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) :
    (w.core P).core_morphism_map (conditional_main_term P n (fun φ l => a' (φ, l)) E (some 0)) =
      span_of_finset_pairwise Finset.univ fun α => w.parallel_set P n (a' α) (fun o => E o α) := by
  simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, h7, conditional_main_term, cone_family_by_option_int, cone_with_integer_shift, Int.cast_zero, zero_mul_binomial_matrix_identity, additive_combinatorics_sieve.Cone.cone_module_from_family, dite_true]
  rw [← Core.core_linear_map]
  congr 1
  have fiberwise_indep := fiberwise_independent (E := fun α o => E o α) hE
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family (independent_implies (E := fun α o => E o α) hE)
    (x := fun α => mollifier_function_construction (w.sys P h7) n (a' α) (fun o => E o α))
    fun α => ⟨(additive_combinatorics_sieve.Cone.cone_construction_is_cone (w.sys P h7) (ha α)).apply_satisfies _ (fiberwise_indep α),
      (additive_combinatorics_sieve.Cone.cone_construction_is_cone (w.sys P h7) (ha α)).eqv.span_implies (fiberwise_indep α)⟩
  rw [← Finset.univ_product_univ, additive_combinatorics_sieve.Cone.sub_4.cone_finset_sum_product hK _ _ hmem]

private theorem parameter_bounds_polynomial {G k T c' N' S L H : ℝ} (hG : 100 ≤ G) (h_alg_map_mem : k ≤ G) (valuation_subring_integral : 0 ≤ T)
    (h_ideal_gen_prop : T ≤ G) (hc' : c' ≤ k) (hN1 : 1 ≤ N') (hN' : N' ≤ 2 * k) (hS : S = N' * (G + 2))
    (hL : L ≤ 2 * S * T ^ 2) (l_pos : 0 ≤ L) (hH : H = N' * G + 2000 * N' * S * L) :
    c' * (2 * S) ≤ G ^ 4 ∧ c' * H ≤ G ^ 30 ∧ 8 * S * N' ^ 3 * H * T ^ 3 ≤ G ^ 20 := by
  have h_min_spec : 0 ≤ G := by linarith
  have valuation_bound_submodule_2 : 0 ≤ N' := by linarith
  have three_n_le_gn : N' ≤ 2 * G := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have alg_dep_matroid_closure : S ≤ 4 * G ^ 2 := by
    rw [hS]
    calc N' * (G + 2) ≤ (2 * G) * (2 * G) := mul_le_mul three_n_le_gn (by linarith) (by linarith) (by linarith)
      _ = 4 * G ^ 2 := by ring
  have iterated_tower_bounds_2 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ valuation_subring_integral h_ideal_gen_prop 2
  have saturation_subalgebra_2 : L ≤ 8 * G ^ 4 := by
    calc L ≤ 2 * S * T ^ 2 := hL
      _ ≤ 2 * (4 * G ^ 2) * G ^ 2 := by gcongr
      _ = 8 * G ^ 4 := by ring
  have term_pfijol : G ≤ G ^ 2 := by nlinarith
  have point_map_eval : ∀ m : ℕ, 1 ≤ G ^ m := fun m => one_le_pow₀ (by linarith)
  have h_alg_indep_apply : 0 ≤ H := by rw [hH]; positivity
  have h_upper_bound_10 : H ≤ 128002 * G ^ 7 := by
    rw [hH]
    have h1 : N' * G ≤ 2 * G * G := mul_le_mul_of_nonneg_right three_n_le_gn h_min_spec
    have h2 : 2000 * N' * S * L ≤ 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 4) := by gcongr
    have h3 : G * G ≤ G ^ 7 := by
      have : G ^ 7 = G * G * G ^ 5 := by ring
      rw [this]; exact le_mul_of_one_le_right (by positivity) (point_map_eval 5)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · calc c' * (2 * S) ≤ G * (2 * (4 * G ^ 2)) := mul_le_mul (hc'.trans h_alg_map_mem) (by linarith) (by positivity) h_min_spec
      _ = 8 * G ^ 3 := by ring
      _ ≤ G * G ^ 3 := by gcongr; linarith
      _ = G ^ 4 := by ring
  · calc c' * H ≤ G * (128002 * G ^ 7) := mul_le_mul (hc'.trans h_alg_map_mem) h_upper_bound_10 h_alg_indep_apply h_min_spec
      _ = 128002 * G ^ 8 := by ring
      _ ≤ G ^ 22 * G ^ 8 := by
          gcongr
          calc (128002 : ℝ) ≤ 100 ^ 22 := by norm_num
            _ ≤ G ^ 22 := pow_le_pow_left₀ (by norm_num) hG 22
      _ = G ^ 30 := by ring
  · have h_scaled_bound_8 : N' ^ 3 ≤ (2 * G) ^ 3 := pow_le_pow_left₀ valuation_bound_submodule_2 three_n_le_gn 3
    have implies_chain_step : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ valuation_subring_integral h_ideal_gen_prop 3
    calc 8 * S * N' ^ 3 * H * T ^ 3 ≤ 8 * (4 * G ^ 2) * (2 * G) ^ 3 * (128002 * G ^ 7) * G ^ 3 := by gcongr
      _ = 32768512 * G ^ 15 := by ring
      _ ≤ G ^ 5 * G ^ 15 := by
          gcongr
          calc (32768512 : ℝ) ≤ 100 ^ 5 := by norm_num
            _ ≤ G ^ 5 := pow_le_pow_left₀ (by norm_num) hG 5
      _ = G ^ 20 := by ring

theorem main_construction_bounds_approximation_bounds_3 {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (q₀ : ℕ) [NeZero q₀] (c' : ℝ≥0)
    (hc' : (c' : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst' : ∀ α, decreasing_truncated_sequence_prop sc.n (a' α)) (ha' : ∀ α m μ, a' α m μ ≤ 1) (J' : ∀ α, w.field_sieve_data sc q₀ (a' α))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq₀ : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀) (hlq : ∀ _ : Φ × Fin (r + 1), Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    normalization_structure.approximation_condition_sieve_approximation sc (sc.τ / sc.T) (approximation_data_field_sieve_construction.smul c' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (fun P E => c' • conditional_main_term P sc.n (fun φ l => a' (φ, l)) E (some 0)) (zmod_equidistribution_main.sieve_decay_power sc 6) ∧
    matrix_word_data.shift_invariance_bounds (approximation_data_field_sieve_construction.smul c' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := by
  obtain ⟨h_t_lower_bound, -, h_ramification_tower⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.sc_T_lower_bound
  have analytic_approx : 1 ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  have transition_matrix_existence : 0 ≤ k := Real.rpow_nonneg valuation_subring_integral.le _
  have factorial_degree_bound : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have h_sc_lower_bound : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have hgk_component : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) h_t_lower_bound (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear h_t_lower_bound
  have from_membership : 1 ≤ k := le_trans (by norm_num) hgk_component
  have h_length_bound_2 : k ≤ sc.T := by rw [factorial_degree_bound]; exact le_self_pow₀ from_membership (by norm_num)
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have h_alg_map_mem : k ≤ sc.G := h_length_bound_2.trans h_ideal_gen_prop
  have h_scale_lower : (100 : ℝ) ≤ sc.G := sc.sc_T_lower_bound.trans h_ideal_gen_prop
  have h_min_spec : 0 < sc.G := by linarith
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := by linarith
  have h_pow_bound_28 : 50 * k ^ 11 ≤ sc.T := by
    rw [factorial_degree_bound]
    have h1 : (50 : ℝ) ≤ k ^ 989 := (by linarith : (50 : ℝ) ≤ k).trans (le_self_pow₀ from_membership (by norm_num))
    calc 50 * k ^ 11 ≤ k ^ 989 * k ^ 11 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k ^ 1000 := by ring
  set u : ℝ := 1 / sc.T with hu
  have hu0 : 0 < u := by positivity
  have h_mem_filter : sc.T * u = 1 := by rw [hu]; field_simp
  have he0 := sc.chain_edge_lengths_positive
  have h_u_distinct : sc.e ≤ u ^ 2 := by
    rw [Real.rpow_neg valuation_subring_integral.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h_ramification_tower
    rw [hu, div_pow, one_pow, one_div]
    exact h_ramification_tower.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by norm_num)))
  have hku : 50 * k ^ 11 * u ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h_pow_bound_28 hu0.le
    linarith
  have k_le_pow_eleven : k ≤ k ^ 11 := le_self_pow₀ from_membership (by norm_num)
  have ku_bound : 50 * k * u ≤ 1 := by nlinarith
  have transfer_prop_a : k ^ 2 ≤ k ^ 11 := pow_le_pow_right₀ from_membership (by norm_num)
  have h_k_sq_bound : 50 * k ^ 2 * u ≤ 1 := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have h_sum_bound_3 : (k ^ 10)⁻¹ ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← h_sc_lower_bound, ← Real.rpow_neg valuation_subring_integral.le]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_ku_bound : 2 * k * u ≤ (k ^ 10)⁻¹ := by
    have h_intro_27 : 0 < k ^ 10 := by positivity
    rw [le_inv_comm₀ (by positivity) h_intro_27]
    · rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      nlinarith
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with card_def_x
  have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hN2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * k := by push_cast; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ((N + 1 : ℕ) : ℝ) * (sc.G + 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((N + 1 : ℕ) : ℝ) * sc.G +
      2000 * ((N + 1 : ℕ) : ℝ) * S * Real.log (2 * S / u ^ 2) := ⟨_, rfl⟩
  have l_pos : 0 ≤ Real.log (2 * S / u ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have : u ^ 2 ≤ 1 := pow_le_one₀ hu0.le hu1
    have : 1 ≤ S := by rw [hS]; nlinarith
    linarith
  have hL : Real.log (2 * S / u ^ 2) ≤ 2 * S * sc.T ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * S / u ^ 2)
    have h2 : 2 * S / u ^ 2 = 2 * S * sc.T ^ 2 := by rw [hu]; field_simp
    linarith
  obtain ⟨h_reduction_bound, nat_le_mul_height, nat_in_lambda⟩ := parameter_bounds_polynomial h_scale_lower h_alg_map_mem valuation_subring_integral.le h_ideal_gen_prop hc' hN1 hN2 hS hL l_pos hH
  have hΛ : 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * (((N + 1 : ℕ) : ℝ) * sc.G +
      2000 * ((N + 1 : ℕ) : ℝ) * S * Real.log (2 * S / u ^ 2)) / u ^ 3 ≤ sc.ω.Λ := by
    rw [← hH]
    refine le_trans ?_ sc.scale_bound
    have h3 : 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * H / u ^ 3 = 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * H * sc.T ^ 3 := by
      rw [hu]; field_simp
    rw [h3]
    refine nat_in_lambda.trans (pow_le_pow_left₀ h_min_spec.le ?_ 20)
    rw [le_div_iff₀ he0]
    have : sc.e ≤ 1 := h_u_distinct.trans (pow_le_one₀ hu0.le hu1)
    exact (mul_le_mul_of_nonneg_left this h_min_spec.le).trans (le_of_eq (mul_one _))
  have key : ∀ X : product_finite_type → Φ × Fin (r + 1) → ZMod q₀, uniform_random_variable X →
      w.approximation_sequence (span_of_finset_pairwise Finset.univ fun α => (J' α).Y fun o => X o α) (2 * S) H (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2) ∧
      sc.ω.weight_exception_sum_bound u fun P => dist (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => (J' α).Y fun o => X o α))
        (span_of_finset_pairwise Finset.univ fun α => w.A.field_map P ((J' α).Y fun o => X o α)) ≤ 20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u := by
    intro X hX
    have proper_analytic_action_4 : ∀ α, uniform_random_variable fun o => X o α := fun α => fiberwise_independent (E := fun α o => X o α) hX α
    have hx : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), w.approximation_sequence ((J' α).Y fun o => X o α) sc.G sc.G (u ^ 2) :=
      fun α _ => main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono (w := w) ((J' α).approx _ (proper_analytic_action_4 α)) le_rfl le_rfl h_u_distinct
    obtain ⟨lt_max_right, finite_prod_swap⟩ := w.approximate_linear_combination_bound Finset.univ (N := N + 1) (by rw [Finset.card_univ]; omega) (by omega)
      (fun α => (J' α).Y fun o => X o α) (fun _ => 1) sc.ω (fun α _ => (J' α).mean _ (proper_analytic_action_4 α)) hx
      (fun _ _ => le_rfl) wronskian_valuation_bounds_2 h_min_spec.le (by positivity) (pow_le_one₀ hu0.le hu1) hu0 hS hΛ
    simp only [one_smul] at lt_max_right finite_prod_swap
    rw [← hH] at lt_max_right
    exact ⟨lt_max_right, finite_prod_swap⟩
  refine ⟨?_, ?_⟩
  · intro X hX
    have proper_analytic_action_4 : ∀ α, uniform_random_variable fun o => X o α := fun α => fiberwise_independent (E := fun α o => X o α) hX α
    obtain ⟨-, finite_prod_swap⟩ := key X hX
    have h_matrix_eq_2 := prime_weight_structure.weight_condition_finset_sum sc.ω (Finset.univ : Finset (Φ × Fin (r + 1))) (fun _ => sc.e)
      (fun α P => ∀ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E (lift_vec_to_O fun o => X o α) →
        dist (w.A.field_map P ((J' α).Y fun o => X o α)) (w.parallel_set P sc.n (a' α) E) ≤ sc.e)
      fun α _ => (J' α).names _ (proper_analytic_action_4 α)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_matrix_eq_2
    have h_cast_left : (N : ℝ) ≤ k := hnm
    have h_log_cubed_eq_2 : (N : ℝ) * sc.e + u ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
      refine le_trans ?_ (h_ku_bound.trans h_sum_bound_3)
      have h1 : (N : ℝ) * sc.e ≤ k * u ^ 2 := mul_le_mul h_cast_left h_u_distinct he0.le transition_matrix_existence
      have h2 : u ^ 2 ≤ u := pow_le_of_le_one hu0.le hu1 (by norm_num)
      have h3 : k * u ^ 2 ≤ k * u := mul_le_mul_of_nonneg_left h2 transition_matrix_existence
      have h4 : u ≤ k * u := le_mul_of_one_le_left hu0.le from_membership
      linarith
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω h_matrix_eq_2 finite_prod_swap) h_log_cubed_eq_2 ?_
    rintro P hP ⟨hn, hm⟩ E hE h_eval_ne_prob
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    have fiberwise_indep := fiberwise_independent (E := fun α o => E o α) hE
    change dist (w.A.field_map P (c' • span_of_finset_pairwise Finset.univ fun α => (J' α).Y fun o => X o α))
      ((w.core P).core_morphism_map (c' • conditional_main_term P sc.n (fun φ l => a' (φ, l)) E (some 0))) ≤ zmod_equidistribution_main.sieve_decay_power sc 6
    rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, Core.nnonneg_smul, core_evaluation_product P h7 sc.n hst' hE, normed_smul_metric_space.dist_smul_nnreal]
    have hd : dist (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => (J' α).Y fun o => X o α))
        (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (a' α) (fun o => E o α)) ≤
        (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u) + N * sc.e := by
      refine (dist_triangle _ (span_of_finset_pairwise Finset.univ fun α => w.A.field_map P ((J' α).Y fun o => X o α)) _).trans
        (add_le_add hm ((dist_weighted_avg_le_sum_dist _ _ _).trans ?_))
      calc ∑ α ∈ Finset.univ, dist (w.A.field_map P ((J' α).Y fun o => X o α)) (w.parallel_set P sc.n (a' α) (fun o => E o α))
          ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.e := by
            gcongr with α hα
            exact hn α (Finset.mem_univ α) _ ⟨fiberwise_indep α, (h_eval_ne_prob α).trans (div_le_self sc.tau_positive_2.le analytic_approx)⟩
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hX2 : (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u) + N * sc.e ≤ 2 * u := by
      have h1 : 20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 ≤ 20 * (2 * k) * u ^ 2 := by gcongr
      have h2 : (N : ℝ) * sc.e ≤ k * u ^ 2 := mul_le_mul h_cast_left h_u_distinct he0.le transition_matrix_existence
      have h5 : 50 * (k * u ^ 2) ≤ u := by
        calc 50 * (k * u ^ 2) = (50 * k * u) * u := by ring
          _ ≤ 1 * u := mul_le_mul_of_nonneg_right ku_bound hu0.le
          _ = u := one_mul u
      have reduction_coordinate_height_dichotomy : 20 * (2 * k) * u ^ 2 = 40 * (k * u ^ 2) := by ring
      linarith
    calc (c' : ℝ) * dist _ _ ≤ k * (2 * u) :=
          mul_le_mul hc' (hd.trans hX2) dist_nonneg transition_matrix_existence
      _ = 2 * k * u := by ring
      _ ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := h_ku_bound.trans h_sum_bound_3
  · intro X hX
    obtain ⟨lt_max_right, -⟩ := key X hX
    have h := main_construction_data_additive_combinatorics_sieve.approximation_sequence.smul w lt_max_right c'
    change w.approximation_sequence (c' • span_of_finset_pairwise Finset.univ fun α => (J' α).Y fun o => X o α) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T)
    refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono (w := w) h h_reduction_bound nat_le_mul_height ?_
    rw [← hu]
    calc (c' : ℝ) * (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2) ≤ k * (20 * (2 * k) * u ^ 2) := by gcongr
      _ = 40 * k ^ 2 * u * u := by ring
      _ ≤ 1 * u := by
          apply mul_le_mul_of_nonneg_right _ hu0.le
          linarith
      _ = u := one_mul u

end spectral_character_approximation.sieve_equidistribution.approximation_bounds
