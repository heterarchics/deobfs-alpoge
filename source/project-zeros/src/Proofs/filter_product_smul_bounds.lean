module

public import Proofs.zmod_tuple_bijections
public import Proofs.three_point_sieve
public import Proofs.predicate_height_bounds
public import Proofs.rational_approximation_bounds_4
public import Proofs.cone_divergence_independence
public import Proofs.equidistribution_mean_bound
public import Proofs.ball_truncation_lattice
public import Proofs.signed_support_pairing_inverse

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_product_and_smul_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

private theorem filter_product_bound_filter_product_and_smul_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (h_delta_le_s : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : prime_weight_structure)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, approximation_data_field_sieve_construction w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (h_last_hyp_2 : D ≤ S) (h : ∀ α, matrix_word_data.shift_invariance_bounds (F α) R D o) :
    matrix_word_data.shift_invariance_bounds (approximation_data_field_sieve_construction.iInf_mem_x F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have h_not_in_ideal_3 : ∀ α, uniform_random_variable fun o => X o α := fun α =>
    ((indep_pi_iff (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (h_not_in_ideal_3 α)
  choose u hu hdu using h'
  obtain ⟨v, boolean_component_weight, h_forall_k_j, -⟩ := rat_approx_finite_set w.f_prime_additive ω hS h_delta_le_s hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => h_last_hyp_2) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at boolean_component_weight h_forall_k_j
  refine ⟨v, boolean_component_weight, ?_⟩
  have hsum : dist (span_of_finset_pairwise Finset.univ u) (span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (dist_weighted_avg_le_sum_dist _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have distance_triangle_ineq := dist_triangle v (span_of_finset_pairwise Finset.univ u) (span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

private theorem filter_smul_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (Q α) (st α))
    (wt : σ → ℝ≥0) (K : ℝ) (hK : 1 ≤ K) (hN : (Fintype.card σ : ℝ) ≤ K) (hwt : ∀ α, (wt α : ℝ) ≤ K)
    (c : ℝ≥0) (hc : (c : ℝ) ≤ 4) (g : Γ → ∀ α, ZMod (Q α)) (hg : uniform_fiber_cardinality g)
    (hG : 10 ^ 12 ≤ sc.G) (hKG : 100 * K ^ 3 ≤ sc.G) (hΛ : sc.G ^ 2240 ≤ sc.ω.Λ) :
    matrix_word_data.shift_invariance_bounds (approximation_data_field_sieve_construction.smul c (matrix_word_data.preimage_2 g hg (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul (wt α) (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
      (sc.G ^ 2) (sc.G ^ 20) (9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹)) := by
  set G := sc.G with h_zero_2
  set δ : ℝ := (G ^ 2)⁻¹ with h_det_eq_6
  have wronskian_valuation_bounds_2 : 1 ≤ G := by linarith
  have h_min_spec : 0 < G := by linarith
  have valuation_bound_submodule_2 : 0 ≤ (Fintype.card σ : ℝ) := Nat.cast_nonneg _
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have h_delta_nonneg_3 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ wronskian_valuation_bounds_2)
  have l_pos : 0 ≤ Real.log (G ^ 16) := Real.log_nonneg (one_le_pow₀ wronskian_valuation_bounds_2)
  have hL : Real.log (G ^ 16) ≤ 16 * G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos h_min_spec]
  have k_subset_k' : K ^ 2 ≤ K ^ 3 := by nlinarith
  have hK2 : 100 * K ^ 2 ≤ G := by linarith
  have h_le_k : K ≤ G := by nlinarith
  have house_pow_le_pow_house : ∀ a b : ℕ, a ≤ b → G ^ a ≤ G ^ b := fun a b h => pow_le_pow_right₀ wronskian_valuation_bounds_2 h
  have reduce_polynomial_identity_to_S : ∀ a b : ℕ, a < b → 10 ^ 12 * G ^ a ≤ G ^ b := fun a b h =>
    calc 10 ^ 12 * G ^ a ≤ G * G ^ a := mul_le_mul_of_nonneg_right hG (by positivity)
      _ = G ^ (a + 1) := by ring
      _ ≤ G ^ b := house_pow_le_pow_house _ _ h
  have term_pfijol : G ≤ G ^ 2 := by simpa using house_pow_le_pow_house 1 2 (by norm_num)
  have h_one_le_sq : 1 ≤ G ^ 2 := one_le_pow₀ wronskian_valuation_bounds_2
  have h_pow_bound_26 : G ≤ G ^ 16 := by simpa using house_pow_le_pow_house 1 16 (by norm_num)
  have hr : matrix_word_data.parameter_constraints_predicate_height_bounds (G ^ 16) (G ^ 2) δ :=
    { s_lower_bound_2 := by linarith
      h_height_lower_bound_2 := (by linarith : (10 : ℝ) ^ 9 ≤ G).trans term_pfijol
      s_one_le_s := house_pow_le_pow_house 2 16 (by norm_num)
      s1_pow_eight_le_s := by  rw [← pow_mul]
      delta_lower_bound := le_of_eq (one_div _)
      delta_le_one_3 := hδ1
      leaf_x := ⟨sc.ω, by rw [← pow_mul]; exact (house_pow_le_pow_house _ _ (by norm_num)).trans hΛ⟩ }
  have h_cast_nonneg_3 : G ≤ G ^ 16 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have := reduce_polynomial_identity_to_S 1 16 (by norm_num)
    simp only [pow_one] at this
    linarith
  have h1 : ∀ α, matrix_word_data.shift_invariance_bounds (approximation_data_field_sieve_construction.smul (wt α) (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (K * G + 1)
      (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) (K * sc.e + δ) := by
    intro α
    have hw := hwt α
    refine matrix_word_data.predicate_monotone_upper_predicate_height_bounds (matrix_word_data.predicate_smul_bound hr (wt α) (by linarith) term_pfijol h_cast_nonneg_3
      (fun X hX => (J α).toapproximation_structure_field_sieve_construction.approx X hX)) ?_ ?_ ?_
    · have := mul_le_mul_of_nonneg_right hw h_min_spec.le; linarith
    · have := mul_le_mul_of_nonneg_right hw h_min_spec.le; linarith
    · have := mul_le_mul_of_nonneg_right hw he0.le; linarith
  have bound_result_2 : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ 16 * G ^ 13 :=
    calc (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = 16 * G ^ 13 := by ring
  have kg_le_g_sq : K * G ≤ G ^ 2 := by nlinarith
  have hR1 : K * G + 1 ≤ G ^ 16 := by linarith [reduce_polynomial_identity_to_S 2 16 (by norm_num)]
  have hD1 : K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ G ^ 16 := by
    linarith [reduce_polynomial_identity_to_S 2 16 (by norm_num), reduce_polynomial_identity_to_S 13 16 (by norm_num)]
  have h2 := filter_product_bound_filter_product_and_smul_bounds (S := G ^ 16) (δ := δ) hr.s_lower_bound_2
    (by rw [one_div]; exact inv_anti₀ (by positivity) (house_pow_le_pow_house 2 16 (by norm_num))) hδ1 sc.ω
    (by rw [← pow_mul]; exact (house_pow_le_pow_house _ _ (by norm_num)).trans hΛ) (by linarith) hR1 hD1 h1
  have h3 := matrix_word_data.predicate_preserved_under_map hg h2

  have hK0 : 0 ≤ K := by linarith
  have prime_ideal_nonneg : 0 ≤ K * G := mul_nonneg hK0 h_min_spec.le
  have g2_bound : 10 ^ 12 * G ≤ G ^ 2 := by simpa using reduce_polynomial_identity_to_S 1 2 (by norm_num)
  have h_pow_bound_2 : (10 : ℝ) ^ 12 ≤ G ^ 2 := by simpa using reduce_polynomial_identity_to_S 0 2 (by norm_num)
  have kg_bound : 100 * (K ^ 2 * G) ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hK2 h_min_spec.le]
  have h_reduction_bound : (Fintype.card σ : ℝ) * (K * G + 1) ≤ K * (K * G + 1) := mul_le_mul_of_nonneg_right hN (by linarith)
  have valuation_compat : (Fintype.card σ : ℝ) * (K * G + 1) + δ ≤ G ^ 2 / 100 + G + 1 := by linarith
  have card_bound_ineq : (Fintype.card σ : ℝ) * (K * G + 1) + δ ≤ G ^ 2 := by linarith
  have h_sum_nonneg_11 : 0 ≤ (G ^ 2) ^ 6 * Real.log (G ^ 16) := mul_nonneg (by positivity) l_pos
  have hA : (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) ≤ K * (K * G + 16 * G ^ 13) :=
    mul_le_mul hN (by linarith) (by linarith) hK0
  have second_chosen_bound : 0 ≤ (Fintype.card σ : ℝ) * (K * G + 1) + 1 := by
    have := mul_nonneg valuation_bound_submodule_2 (by linarith : (0 : ℝ) ≤ K * G + 1); linarith
  have hB0 : (Fintype.card σ : ℝ) * (K * G + 1) + 1 ≤ G ^ 2 := by linarith
  have hB : 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) ≤ 2 * 10 ^ 5 * K * G ^ 2 * (16 * G) :=
    mul_le_mul (mul_le_mul (by linarith) hB0 second_chosen_bound (mul_nonneg (by norm_num) hK0)) hL l_pos
      (mul_nonneg (mul_nonneg (by norm_num) hK0) (by positivity))
  have h_k_g_power : K * G ^ 13 ≤ G ^ 14 := by
    have := mul_le_mul_of_nonneg_right h_le_k (by positivity : (0 : ℝ) ≤ G ^ 13); linarith
  have h_k_g_pow : K * G ^ 3 ≤ G ^ 4 := by
    have := mul_le_mul_of_nonneg_right h_le_k (by positivity : (0 : ℝ) ≤ G ^ 3); linarith
  have local_cont_diff_congruence_2 : (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) + 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) ≤
      G ^ 16 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith [reduce_polynomial_identity_to_S 14 16 (by norm_num), reduce_polynomial_identity_to_S 4 14 (by norm_num), reduce_polynomial_identity_to_S 2 14 (by norm_num)]
  have h_card_bound_42 : 0 ≤ (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) + 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) := by
    have := mul_nonneg valuation_bound_submodule_2 (by linarith : (0 : ℝ) ≤ K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16))
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 5) valuation_bound_submodule_2) second_chosen_bound) l_pos
    linarith
  have h4 := matrix_word_data.predicate_smul_bound hr c (by linarith) card_bound_ineq local_cont_diff_congruence_2 h3
  refine matrix_word_data.predicate_monotone_upper_predicate_height_bounds h4 ?_ ?_ ?_
  · have := mul_nonneg valuation_bound_submodule_2 (by linarith : (0 : ℝ) ≤ K * G + 1)
    have := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * (K * G + 1) + δ)
    linarith
  · have := mul_le_mul_of_nonneg_right hc h_card_bound_42
    linarith [reduce_polynomial_identity_to_S 16 20 (by norm_num), reduce_polynomial_identity_to_S 13 20 (by norm_num)]
  · have zero_in_ideal : 0 ≤ K * sc.e + δ := by have := mul_nonneg hK0 he0.le; linarith
    have hO : (Fintype.card σ : ℝ) * (K    * sc.e + δ) ≤ K * (K * sc.e + δ) := mul_le_mul_of_nonneg_right hN zero_in_ideal
    have h_comap_over : 0 ≤ (Fintype.card σ : ℝ) * (K * sc.e + δ) + δ := by have := mul_nonneg valuation_bound_submodule_2 zero_in_ideal; linarith
    have := mul_le_mul_of_nonneg_right     hc h_comap_over
    have h_k_le_k_sq : K ≤ K ^ 2 := by nlinarith
    have h1K : 1 ≤ K ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right     h_k_le_k_sq h_delta_nonneg_3.le
    have := mul_le_mul_of_nonneg_right     h1K h_delta_nonneg_3.le
    have := mul_nonneg (by positivity :    (0 : ℝ) ≤ K ^ 2) he0.le
    linarith

theorem main_filter_existence_filter_product_and_smul_bounds : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.field_sieve_data sc (Q i) a) (v : option_int_type),
      matrix_word_data.shift_invariance_bounds (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (filter_construction_from_bijective (κ := κ) J v)) (R / ϖ) (sc.G ^ 20) (zmod_equidistribution_main.sieve_decay_power sc 2) := by
  refine ⟨3000, ?_⟩
  intro w sc g hE Θ hΘ h_scaled_bound_le_threshold κ m hm h_m_le_theta kappa_le_theta ϖ R h_sc_bound_2 _ hR _ Q _ _ _ a J v
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have theta_pos_x : ∀ k : ℕ, k ≤ 3000 → Θ ^ k ≤ sc.G := fun k hk =>
    ((pow_le_pow_right₀ h_defect_lower_bound hk).trans h_scaled_bound_le_threshold).trans h_ideal_gen_prop
  set K : ℝ := 2 * Θ ^ 2 with h_k_def_2
  have hK1 : 1 ≤ K := by nlinarith
  have hG : 10 ^ 12 ≤ sc.G := by
    have reduction_coordinate_height_dichotomy : (100 : ℝ) ^ 6 ≤ Θ ^ 6 := pow_le_pow_left₀ (by norm_num) hΘ 6
    have := theta_pos_x 6 (by norm_num)
    norm_num at reduction_coordinate_height_dichotomy ⊢
    linarith
  have hKG : 100 * K ^ 3 ≤ sc.G := by
    have mf_height_exponent_bound : 800 ≤ Θ ^ 2 := by nlinarith
    calc 100 * K ^ 3 = 800 * Θ ^ 6 := by rw [h_k_def_2]; ring
      _ ≤ Θ ^ 2 * Θ ^ 6 := mul_le_mul_of_nonneg_right mf_height_exponent_bound (by positivity)
      _ = Θ ^ 8 := by ring
      _ ≤ sc.G := theta_pos_x 8 (by norm_num)
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := by linarith
  have hΛ : sc.G ^ 2240 ≤ sc.ω.Λ := (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)).trans hE.scale_bound
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ K := by
    have e : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by
      simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
    rw [e, h_k_def_2]
    have := mul_le_mul kappa_le_theta (by linarith : (m : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    nlinarith
  have hwt : ∀ α : is_norm_on_R2 κ m, ((((m : ℝ≥0) - (α.2 : ℕ)) : ℝ≥0) : ℝ) ≤ K := by
    intro α
    have h1 : ((m : ℝ≥0) - (α.2 : ℕ)) ≤ (m : ℝ≥0) := tsub_le_self
    have h2 : ((((m : ℝ≥0) - (α.2 : ℕ)) : ℝ≥0) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    nlinarith
  have h_aeval_eq_submodule : (mk_renaming_perm v : ℝ) ≤ 4 := by cases v <;> norm_num [mk_renaming_perm]
  have key : matrix_word_data.shift_invariance_bounds (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (filter_construction_from_bijective (κ := κ) J v)) (sc.G ^ 2) (sc.G ^ 20)
      (9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹)) := by
    cases v with
    | none =>
      exact filter_smul_bound (Γ := ultrametric_germ_davenport (κ := κ) Q) (fun α : is_norm_on_R2 κ m => J (Fin.rev α.2)) _ K hK1 hcard hwt _
        h_aeval_eq_submodule zmod_tuple_reverse_index (bijective_implies_surjective_on_fintype bijective_index_reversal) hG hKG hΛ
    | some b =>
      exact filter_smul_bound (Γ := ultrametric_germ_davenport (κ := κ) Q) (fun α : is_norm_on_R2 κ m => J α.2) _ K hK1 hcard hwt _
        h_aeval_eq_submodule (zmod_polynomial_update b) (bijective_implies_surjective_on_fintype (zmod_polynomial_update_bijective b)) hG hKG hΛ
  have h_varpi_ne_zero : (0 : ℝ) < ϖ := by linarith
  have all_evals_vanish_3 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ h_varpi_ne_zero]; linarith
  have he : sc.e ≤ 1 / sc.T := sc.linear_log_cubic_bound
  have delta_in_t : (sc.G ^ 2)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ valuation_subring_integral (by nlinarith)
  have hsum : 9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹) ≤ 72 * Θ ^ 4 / sc.T := by
    have h1 : sc.e + (sc.G ^ 2)⁻¹ ≤ 2 / sc.T := by
      rw [show (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T by ring]; linarith
    calc 9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹) ≤ 9 * K ^ 2 * (2 / sc.T) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 72 * Θ ^ 4 / sc.T := by rw [h_k_def_2]; ring
  have h_sum_bound_3 : 72 * Θ ^ 4 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    set y : ℝ := sc.T ^ ((1 / 3 : ℝ) ^ 2) with hy
    have hy0 : 0 < y := Real.rpow_pos_of_pos valuation_subring_integral _
    have h_pow_eq_5 : y ^ 9 = sc.T := by
      rw [hy, ← Real.rpow_mul_natCast valuation_subring_integral.le]; norm_num
    have h_poly_comb_prop_2 : Θ ≤ y := by
      have h_sub_ne_zero : Θ ^ 9 ≤ y ^ 9 := by rw [h_pow_eq_5]; exact (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)).trans h_scaled_bound_le_threshold
      exact (pow_le_pow_iff_left₀ (by linarith) hy0.le (by norm_num)).1 h_sub_ne_zero
    rw [Real.rpow_neg valuation_subring_integral.le, ← hy, div_le_iff₀ valuation_subring_integral, ← h_pow_eq_5]
    have z_sub_x_ne_zero : Θ ^ 8 ≤ y ^ 8 := pow_le_pow_left₀ (by linarith) h_poly_comb_prop_2 8
    have h4 : 72 * Θ ^ 4 ≤ Θ ^ 8 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]
    calc 72 * Θ ^ 4 ≤ y ^ 8 := h4.trans z_sub_x_ne_zero
      _ = y⁻¹ * y ^ 9 := by rw [show y ^ 9 = y * y ^ 8 by ring, ← mul_assoc, inv_mul_cancel₀ hy0.ne', one_mul]
  exact matrix_word_data.predicate_monotone_upper_predicate_height_bounds key all_evals_vanish_3 le_rfl (hsum.trans h_sum_bound_3)

end spectral_character_approximation.Filter.filter_product_and_smul_bounds
