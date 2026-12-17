import Proofs.specialization_height_bounds
import Proofs.fast_growing_iterate_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open entropy_decomposition_determinant NumberField Module diophantine_approximation_height_bounds Height bounded_height_framework.V
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open bounded_height_framework.V.height_bound_assembly (combinatorial_data_structure ideal_witt_vector_condition)
open bounded_height_framework.V.algebraic_independence_bounding (good_function_structure_probabilistic_independence_bounds main_estimates_and_descent system_size_bound)

private def auxiliary_nat_expression_parametrized_height_bounds_3 (g D c s m : ℕ) : ℕ := g * ((D + c + s + 3) * m * g + 2)

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem monotone_fintype_degree_bound {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B}
    {g g' : ℕ} (h : system_size_bound g 𝓜) (hg : g ≤ g') : system_size_bound g' 𝓜 :=
  ⟨h.1.trans hg, integrality_degree_monotone_polynomial_homogenization_lift h.2.1 hg, ⟨h.2.2.1.1.trans hg, fun k => integrality_degree_monotone_polynomial_homogenization_lift (h.2.2.1.2 k) hg⟩,
    fun f => ⟨(h.2.2.2.1 f).1.trans hg, fun k => integrality_degree_monotone_polynomial_homogenization_lift ((h.2.2.2.1 f).2 k) hg⟩,
    fun β => integrality_degree_monotone_polynomial_homogenization_lift (h.2.2.2.2 β) hg⟩

private theorem le_iterate_G_mono_right {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b x : ℕ} (hx : x ≤ b) (i : ℕ) : x ≤ G^[i] b :=
  hx.trans (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function i b)

private theorem iterate_at_least_two {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := hG.g_lower_bound_linear (G^[i] b)
  omega

private theorem sum_of_iterate_bounds_le_next_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hji : j ≤ i) : x + y ≤ G^[i + 1] b :=
  hG.c_plus_8_le_C hx (hG.up hy hji)

private theorem sum_of_iterate_bounds_le_next_iterate_symmetric {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ} (hx : x ≤ G^[j] b) (hy : y ≤ G^[i] b)
    (hji : j ≤ i) : x + y ≤ G^[i + 1] b :=
  hG.c_plus_8_le_C (hG.up hx hji) hy

private theorem aux_expr_le_seventh_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g D c s m b : ℕ} (hg : g ≤ b) (hdc_2 : D + c ≤ G g)
    (hs : s ≤ b) (hm : m ≤ b) : auxiliary_nat_expression_parametrized_height_bounds_3 g D c s m ≤ G^[7] b := by
  have h1 : D + c ≤ G^[1] b := by
    rw [Function.iterate_one]; exact hdc_2.trans (hG.1 hg)
  have h2 : D + c + s ≤ G^[2] b := sum_of_iterate_bounds_le_next_iterate hG h1 (le_iterate_G_mono_right hG hs 0) (by norm_num)
  have h3 : D + c + s + 3 ≤ G^[3] b := hG.c_plus_8_le_C h2 ((by norm_num : 3 ≤ 1000).trans (hG.thousand_le_double_iterate b))
  have h4 : (D + c + s + 3) * m ≤ G^[4] b := hG.entropy_subadditive h3 (le_iterate_G_mono_right hG hm 3)
  have h5 : (D + c + s + 3) * m * g ≤ G^[5] b := hG.entropy_subadditive h4 (le_iterate_G_mono_right hG hg 4)
  have reduction_coordinate_height_dichotomy : (D + c + s + 3) * m * g + 2 ≤ G^[6] b := hG.c_plus_8_le_C h5 (iterate_at_least_two hG 4 b)
  exact hG.entropy_subadditive (le_iterate_G_mono_right hG hg 6) reduction_coordinate_height_dichotomy

private theorem iterate_bounds_for_sum_and_composition {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g l b : ℕ} (hg : g ≤ b) (hl : l ≤ G^[7] b) :
    G (g + l) ≤ G^[9] b ∧ g + G (g + l) ≤ G^[10] b ∧ G (g + G (g + l)) ≤ G^[11] b := by
  have z_sub_x_ne_zero : g + l ≤ G^[8] b := sum_of_iterate_bounds_le_next_iterate_symmetric hG (le_iterate_G_mono_right hG hg 0) hl (by norm_num)
  have h_sub_ne_zero : G (g + l) ≤ G^[9] b := hG.iterate_bound_apply_g z_sub_x_ne_zero
  have eval_sum_result : g + G (g + l) ≤ G^[10] b := sum_of_iterate_bounds_le_next_iterate_symmetric hG (le_iterate_G_mono_right hG hg 0) h_sub_ne_zero (by norm_num)
  exact ⟨h_sub_ne_zero, eval_sum_result, hG.iterate_bound_apply_g eval_sum_result⟩

private theorem linear_expression_le_fifth_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g m b : ℕ} (hg : g ≤ b) (hm : m ≤ b) :
    3 * m * g + 4 ≤ G^[5] b := by
  have h2 : 3 * m ≤ G^[3] b :=
    hG.entropy_subadditive ((by norm_num : 3 ≤ 1000).trans (hG.thousand_le_double_iterate b)) (le_iterate_G_mono_right hG hm 2)
  have h3 : 3 * m * g ≤ G^[4] b := hG.entropy_subadditive h2 (le_iterate_G_mono_right hG hg 3)
  have h4 : 4 ≤ G^[4] b := hG.up ((by norm_num : 4 ≤ 1000).trans (hG.thousand_le_double_iterate b)) (by norm_num)
  exact hG.c_plus_8_le_C h3 h4

private theorem complex_expression_le_nineteenth_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g g' m D l k W A C₁ : ℕ} (hg : g ≤ g') (hm : m ≤ g')
    (hD : D ≤ G g) (hl : l ≤ G^[7] g') (local_witness : k + W ≤ G (g + l)) (hA : A = W + 1) (hC₁ : C₁ = 3 * m * g + 4) :
    G (g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1) ≤ G^[19] g' := by
  obtain ⟨h_sub_ne_zero, eval_sum_result, -⟩ := iterate_bounds_for_sum_and_composition hG hg hl
  have hk : k ≤ G^[9] g' := le_trans (by omega) h_sub_ne_zero
  have hW : W ≤ G^[9] g' := le_trans (by omega) h_sub_ne_zero
  have hA' : A ≤ G^[10] g' := by
    rw [hA]
    exact hG.c_plus_8_le_C hW ((by norm_num : 1 ≤ 2).trans (iterate_at_least_two hG 8 g'))
  have hD' : D ≤ G^[1] g' := by rw [Function.iterate_one]; exact hD.trans (hG.1 hg)
  have hC' : C₁ ≤ G^[5] g' := hC₁ ▸ linear_expression_le_fifth_iterate hG hg hm
  have s1 : g' + (g + G (g + l)) ≤ G^[11] g' := sum_of_iterate_bounds_le_next_iterate_symmetric hG (le_iterate_G_mono_right hG le_rfl 0) eval_sum_result (by norm_num)
  have s2 : g' + (g + G (g + l)) + l ≤ G^[12] g' := sum_of_iterate_bounds_le_next_iterate hG s1 hl (by norm_num)
  have main_theorem_chain_2_main_implication_chains : g' + (g + G (g + l)) + l + D ≤ G^[13] g' := sum_of_iterate_bounds_le_next_iterate hG s2 hD' (by norm_num)
  have main_theorem_chain_3_main_implication_chains : g' + (g + G (g + l)) + l + D + (k + A) ≤ G^[14] g' :=
    sum_of_iterate_bounds_le_next_iterate hG main_theorem_chain_2_main_implication_chains (sum_of_iterate_bounds_le_next_iterate_symmetric hG hk hA' (by norm_num)) (by norm_num)
  have hypotheses_implication_chain : g' + (g + G (g + l)) + l + D + (k + A) + C₁ ≤ G^[15] g' := sum_of_iterate_bounds_le_next_iterate hG main_theorem_chain_3_main_implication_chains hC' (by norm_num)
  have e6_weight_finset : g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W ≤ G^[16] g' := sum_of_iterate_bounds_le_next_iterate hG hypotheses_implication_chain hW (by norm_num)
  have e7_weight_finset : g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1 ≤ G^[17] g' :=
    hG.c_plus_8_le_C e6_weight_finset ((by norm_num : 1 ≤ 2).trans (iterate_at_least_two hG 15 g'))
  exact hG.up (hG.iterate_bound_apply_g e7_weight_finset) (by norm_num)

private theorem three_b_plus_one_le_G_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 3 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
  exact h2.trans (h1.trans (hG.2 b))

theorem lift_preserves_property_instance_parametrized_height_bounds_3 : lift_preserves_property_j_parametrized_height_bounds_3 := by
  intro h_intro_12 term_qrjgoq G G' hG h_intro_3 h_gamma γ Φ B _ _ _ s 𝓜 I g δ C hs h_c_param h_param_10 ps_val_galois hδ hC
  have h_log_height_bound_9 : good_function_structure_probabilistic_independence_bounds G := hG.1
  obtain ⟨D, c₀, hdc_2, h_witness_6⟩ := h_intro_3 γ Φ B s 𝓜 g hs ps_val_galois
  have hsg : s ≤ g := by have := ps_val_galois.1; omega
  have h_term_neg_result : Fintype.card Φ ≤ g := by have := ps_val_galois.1; omega
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have strong_kernel_prop : max C 0 ≤ g := max_le hC hg0
  obtain ⟨l, h_l_eq⟩ : ∃ l, l = auxiliary_nat_expression_parametrized_height_bounds_3 g D c₀ s (Fintype.card Φ) := ⟨_, rfl⟩
  have hl : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ := by
    have hX : (0 : ℝ) ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ := by positivity
    have e1 : (l : ℝ) * δ = (((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2) * (g * δ) := by
      rw [h_l_eq, auxiliary_nat_expression_parametrized_height_bounds_3]; push_cast; ring
    rw [e1]
    have h2 := mul_le_mul_of_nonneg_left strong_kernel_prop hX
    have h3 : (0 : ℝ) ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left hδ h3
    rw [mul_one] at h4
    linarith
  obtain ⟨n, W, k, h_iterate_bound_12, hn, h_w_cond⟩ := h_witness_6 l
  have h_g_leq : g ≤ g + G (g + l) := Nat.le_add_right _ _
  obtain ⟨e, he, hF⟩ := h_gamma γ Φ B s 𝓜 I n k (g + G (g + l)) C h_c_param h_param_10 (monotone_fintype_degree_bound ps_val_galois h_g_leq) hn
    (by omega) (hC.trans (by exact_mod_cast h_g_leq))
  refine ⟨e, he.trans (hG.le (iterate_bounds_for_sum_and_composition h_log_height_bound_9 le_rfl (h_l_eq ▸ aux_expr_le_seventh_iterate h_log_height_bound_9 le_rfl hdc_2 hsg h_term_neg_result)).2.2
    (by norm_num)), fun g' r hg' hr => ?_⟩
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.mp h)
    linarith
  have h_le_seventh_iterate : l ≤ G^[7] g' := h_l_eq ▸ aux_expr_le_seventh_iterate h_log_height_bound_9 (by omega) hdc_2 (by omega) (by omega)
  obtain ⟨A, hA⟩ : ∃ A, A = W + 1 := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 3 * Fintype.card Φ * g + 4 := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ = g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1 := ⟨_, rfl⟩
  have hG₂ : G g₂ ≤ G' g' :=
    hG.le (hg₂ ▸ complex_expression_le_nineteenth_iterate h_log_height_bound_9 (by omega) (by omega) (le_trans (by omega) hdc_2) h_le_seventh_iterate (by omega) hA hC₁)
      (by norm_num)
  have hsize : ∀ κ ∈ {κ : combinatorial_data_structure Φ B s | κ.valid_params_structure l c₀ W A}, algebraic_independence_bounding.matrix_word_data.bounded_coefficient_property_teichmuller_lift_construction g₂ κ := by
    intro κ hκ
    obtain ⟨h_kappa_2, hκ⟩ := hκ
    refine ⟨fun i => (h_kappa_2 i).trans (by omega), ?_⟩
    rcases hκ with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · have := min_le_right (l + c₀ + ∑ i, (κ.e i).natAbs) W
      omega
    · omega
  have hmax : max k A ≤ k + A := max_le (by omega) (by omega)
  have h_g_le_g2 : (g' : ℝ) ≤ g₂ := by exact_mod_cast (show g' ≤ g₂ by omega)
  obtain ⟨ρ', h_one_le_rho, h_rho_valid⟩ := hF {κ | κ.valid_params_structure l c₀ W A} l D (max k A) g₂ (C₁ : ℝ) r (by omega)
    (by exact_mod_cast (show C₁ ≤ g₂ by omega))
    (by have := mul_le_mul_of_nonneg_right h_g_le_g2 hr0.le; linarith) hsize (h_w_cond A I h_c_param)
  have h_rho_prime_pos : 0 < ρ' := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G g₂) : (0 : ℝ) ≤ G g₂) (not_lt.mp h)
    linarith
  have w_pos_3 : (0 : ℝ) < 3 * W + 1 := by positivity
  have power_ineq_hy1 : (3 * W + 1 : ℝ) ≤ G' g' := by
    have := three_b_plus_one_le_G_b h_log_height_bound_9 g₂
    exact_mod_cast (show 3 * W + 1 ≤ G' g' by omega)
  have h_iso : (G g₂ : ℝ) ≤ G' g' := by exact_mod_cast hG₂
  have one_le_pow_bound : 1 ≤ G' g' := by have := h_log_height_bound_9.lower_tail_sup g₂; omega
  refine ⟨min ρ' (1 / (3 * W + 1 : ℝ)), ?_, ?_⟩
  · rcases min_cases ρ' (1 / (3 * W + 1 : ℝ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · have := mul_le_mul_of_nonneg_right h_iso h_rho_prime_pos.le
      linarith
    · rw [mul_one_div, le_div_iff₀ w_pos_3]; linarith
  intro F _ _ J c t ϑ v h_extra_43 h_hypothesis_3 hc h_threshold_pos boolean_component_weight h_analytic_2 hW h_applied a b h_intro_8
  have gaussian_theta_chain : IsUnit (ring_hom_from_pq c t 𝓜.dl) := isUnit_iff_ne_zero.2 h_analytic_2
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (h_c_param F c t ϑ v h_hypothesis_3 gaussian_theta_chain hW h_applied).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', witness_exists_2⟩ :=
    term_qrjgoq γ Φ B s 𝓜 l D c₀ W A (by omega) F v a b hInv
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    exact_mod_cast this
  obtain ⟨h_exists_pair, h_result_3⟩ := h_intro_12 F
  have hm0 : 0 < min ρ' (1 / (3 * W + 1 : ℝ)) := lt_min h_rho_prime_pos (by positivity)
  have threshold_bound : min ρ' (1 / (3 * W + 1 : ℝ)) ≤ 1 / (3 * W + 1 : ℝ) := min_le_right _ _
  have implies_sum_bounds : 1 / (3 * W + 1 : ℝ) ≤ 1 := by
    rw [div_le_one w_pos_3]
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    linarith
  have cardinality_bound_3 : 1 ≤ min ρ' (1 / (3 * W + 1 : ℝ)) * J := ((h_result_3 _).1).trans h_extra_43
  have j_squared_eq_neg_one : 0 < J := by
    rcases le_or_gt J 0 with j_squared_eq_neg_one | j_squared_eq_neg_one
    · linarith [mul_nonpos_of_nonneg_of_nonpos hm0.le j_squared_eq_neg_one]
    · exact j_squared_eq_neg_one
  have h_three_w_le_j : (3 * W + 1 : ℝ) ≤ J := by
    have h1 : 1 ≤ 1 / (3 * W + 1 : ℝ) * J := cardinality_bound_3.trans (mul_le_mul_of_nonneg_right threshold_bound j_squared_eq_neg_one.le)
    rw [one_div_mul_eq_div, le_div_iff₀ w_pos_3, one_mul] at h1
    exact h1
  have remainder_bound : min ρ' (1 / (3 * W + 1 : ℝ)) * J ≤ J := by
    have := mul_le_mul_of_nonneg_right (threshold_bound.trans implies_sum_bounds) j_squared_eq_neg_one.le
    linarith
  have h_min_rho_j_bound : min ρ' (1 / (3 * W + 1 : ℝ)) * J ≤ ρ' * J := mul_le_mul_of_nonneg_right (min_le_left _ _) j_squared_eq_neg_one.le
  have hFE : height_bound_constant_def F ≤ J := by
    rw [← h_exists_pair]
    exact (((h_result_3 1).2.2 _ one_le_pow_bound).trans h_extra_43).trans remainder_bound
  have moller_character_formula : (0 : ℝ) < finrank ℚ F := by linarith
  have one_le_h : ∀ f, logHeight₁ (v f) ≤ finrank ℚ F * max C 0 * J := by
    intro f
    have h := boolean_component_weight f
    simp only [diophantine_approximation_height_bounds.ht] at h
    rw [div_le_iff₀ moller_character_formula] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg j_squared_eq_neg_one.le moller_character_formula.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * finrank ℚ F * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (finrank ℚ F : ℝ) * max C 0 * J :=
          Finset.sum_le_sum fun f _ => one_le_h f
      _ = Fintype.card Φ * finrank ℚ F * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_forall_alg : ∑ f, ht (v f) ≤ Fintype.card Φ * g * J := by
    calc ∑ f, ht (v f) ≤ ∑ _f : Φ, (g : ℝ) * J :=
          Finset.sum_le_sum fun f _ => (boolean_component_weight f).trans (mul_le_mul_of_nonneg_right hC j_squared_eq_neg_one.le)
      _ = Fintype.card Φ * g * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_twenty_over_r_lt_a : (A : ℝ) = W + 1 := by rw [hA]; push_cast; ring
  have h_num_ne_zero : (0 : ℝ) < A := by rw [h_twenty_over_r_lt_a]; positivity
  have zero_character_bounded_denominator : (0 : ℝ) ≤ (W : ℝ) / (A : ℝ) := by positivity
  have integral_valued_implies_bounded_denominator : (W : ℝ) / (A : ℝ) ≤ 1 := by
    rw [div_le_one h_num_ne_zero, h_twenty_over_r_lt_a]; linarith
  have analytic_approx : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) ≤
      3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) := by
    have e1 : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) / (A : ℝ)) := by ring
    rw [e1]
    calc 3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) / (A : ℝ))
        ≤ 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) * ((W : ℝ) / (A : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) zero_character_bounded_denominator
      _ ≤ 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) * 1 := mul_le_mul_of_nonneg_left integral_valued_implies_bounded_denominator (by positivity)
      _ = 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) := mul_one _
  have iterated_tower_bounds_2 : (W : ℝ) * (3 * finrank ℚ F) ≤ finrank ℚ F * J := by
    have := mul_le_mul_of_nonneg_left h_three_w_le_j moller_character_formula.le
    linarith
  have nonneg_product_2 : (0 : ℝ) ≤ finrank ℚ F * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left h_intro_8 (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl nonneg_product_2
  have det_diophantine := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine h_rho_valid F J c t ϑ v u a' b' (((h_result_3 _).2.2 _ hG₂).trans (h_extra_43.trans h_min_rho_j_bound)) h_hypothesis_3
    (fun g => (hc g).trans h_min_rho_j_bound) h_threshold_pos boolean_component_weight ?_ h_analytic_2 hW h_applied
    (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · intro j
    refine (hu j).trans ?_
    have h_c1_eq : (C₁ : ℝ) = 3 * Fintype.card Φ * g + 4 := by rw [hC₁]; push_cast; ring
    rw [h_c1_eq]
    linarith
  · have hsplit : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ) + 3 * finrank ℚ F) =
        (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) + (W : ℝ) * (3 * finrank ℚ F) := by ring
    rw [hsplit] at witness_exists_2
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
