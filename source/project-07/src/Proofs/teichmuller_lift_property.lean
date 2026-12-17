import Proofs.witt_vector_teichmuller_transfer
import Proofs.monotone_radius_bound

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open bounded_height_framework.V.number_field_p_adic_transfer bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.growth_degree_bounds

theorem conditional_lift_preserves_property_f_teichmuller_lift_construction_3 : conditional_lift_preserves_property_f_teichmuller_lift_construction_2 := by
  intro theorem_b_approximate_element_in_ideal G G' h_level_relation_3 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d a a' κ E g
    r₁ hn hsize hden hnum hr₁
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := h_level_relation_3.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with h_r_def
  have h_g_le_n_3 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hr : 1 ≤ g * r := by
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h_r_def, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  let _ : Fintype (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) with hm
  have remainder_bound : m ≤ (κ + 1) ^ Fintype.card σ := card_bounded_degree_exponents σ κ
  set c₀ := (algebra d g n k a a' κ E hn).choose with hc₀
  have c0_le_t1 : c₀ ≤ G (d + g + n + k + a + a' + κ + E) :=
    (algebra d g n k a a' κ E hn).choose_spec.1
  set residue_norm_map : ℕ := G (d + m) with hc_le_n
  have h_extend_scalars : (short d (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)).choose ≤ residue_norm_map :=
    (short d (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + residue_norm_map + 2 with h_min_model
  set fixed_point_automorphism : ℕ := G g * (k + 1) + 2 * d with h_find_spec
  set T : ℕ := k + a * k + (d + 1 + E) * fixed_point_automorphism + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * g * (4 * W₀ * d * g + 1) ^ j with hΓ
  have partial_sum_bound : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    geometric_series_bound_iterate_growth_coefficient A W₀ d g hr
  set gamma_sum : ℕ := ∑ j ∈ Finset.range d, Γ j with eq_sum_gamma
  set K₁ : ℕ := k + d * (2 * fixed_point_automorphism + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + a + a' + κ + E + gamma_sum) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + gamma_sum + N₂ + K₁ with hk'
  have k_pos : 0 < k' := by omega
  set ρ' := (wide d (variable_index_type_number_field_p_adic_transfer α β (bounded_degree_exponent_type_iterate_growth_coefficient σ κ))
    (β ⊕ Bool ⊕ (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) × (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)) n (d + 1) k' hn k_pos).choose with h_one_le_rho
  have h_rho_prime_prop := (wide d (variable_index_type_number_field_p_adic_transfer α β (bounded_degree_exponent_type_iterate_growth_coefficient σ κ))
    (β ⊕ Bool ⊕ (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) × (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)) n (d + 1) k' hn k_pos).choose_spec.1
  set X : ℕ := d + Fintype.card (variable_index_type_number_field_p_adic_transfer α β (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) × (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)) + n +
    (d + 1) + k' with hX
  set R : ℕ := 4 * g * (residue_norm_map + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * G X with hR
  have h_smul_collinear : R ≤ G' g := by
    have h0 : ∀ x, x ≤ g → x ≤ G^[0] g := fun x h => h
    have moller_character_formula := h0 d (by omega)
    have quadratic_form_real_part_nonnegativity := h0 n (by omega)
    have transition_matrix_existence := h0 k (by omega)
    have ha0 := h0 a (by omega)
    have h_a_ne_zero := h0 a' (by omega)
    have h_nonneg_expression := h0 κ (by omega)
    have h_e_eq_zero := h0 E (by omega)
    have hα0 := h0 (Fintype.card α) (by omega)
    have beta_ne_zero := h0 (Fintype.card β) (by omega)
    have h_sigma_exists := h0 (Fintype.card σ) (by omega)
    have h1 := iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG 1 g
    have h2 := iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG 2 g
    have h4 := iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG 4 g
    have z_sub_x_ne_zero := iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG 8 g
    have m_ge_three : m ≤ G^[3] g := remainder_bound.trans (two_pow_q_le_C hG (c_plus_8_le_C hG h_nonneg_expression h1) h_sigma_exists)
    have h_iterate_bound_19 : residue_norm_map ≤ G^[5] g := iterate_bound_apply_g hG (iterate_upper_bound_transitivity_teichmuller_lift_construction hG (c_plus_8_le_C hG moller_character_formula m_ge_three) le_rfl)
    have h_iterate_bound_27 : N₂ ≤ G^[3] g := iterate_bound_apply_g hG (c_plus_8_le_C hG (h0 g le_rfl) h1)
    have h_c0_le : c₀ ≤ G^[2] g :=
      c0_le_t1.trans (iterate_bound_apply_g hG (iterate_upper_bound_transitivity_teichmuller_lift_construction hG (c_plus_8_le_C hG (h0 g le_rfl) (h0 g le_rfl))
        le_rfl |>.trans' (by omega)))
    have h_w0_le_iter : W₀ ≤ G^[7] g := c_plus_8_le_C hG (c_plus_8_le_C hG (entropy_subadditive hG h_nonneg_expression transition_matrix_existence) h_iterate_bound_19) h2 |>.trans
      (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g)
    have h_iterate_bound_23 : fixed_point_automorphism ≤ G^[4] g := (c_plus_8_le_C hG (entropy_subadditive hG (iterate_bound_apply_g hG (h0 g le_rfl))
      (c_plus_8_le_C hG transition_matrix_existence h1)) (entropy_subadditive hG h2 moller_character_formula)).trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g)
    have h_t_sq_ge_9 : T ≤ G^[9] g := (c_plus_8_le_C hG (c_plus_8_le_C hG (c_plus_8_le_C hG transition_matrix_existence (entropy_subadditive hG ha0 transition_matrix_existence))
      (entropy_subadditive hG (c_plus_8_le_C hG (c_plus_8_le_C hG moller_character_formula h1) h_e_eq_zero) h_iterate_bound_23)) (entropy_subadditive hG h2 h_w0_le_iter)).trans
      (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g)
    have h_a_le_iterated_g : A ≤ G^[13] g := (c_plus_8_le_C hG (c_plus_8_le_C hG (c_plus_8_le_C hG (entropy_subadditive hG h_c0_le h_t_sq_ge_9) h1)
      (entropy_subadditive hG h_a_ne_zero h_w0_le_iter)) (entropy_subadditive hG (entropy_subadditive hG moller_character_formula h_a_ne_zero) h_w0_le_iter)).trans
      (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g)
    have h_iterate_bound_30 : 4 * W₀ * d * g + 1 ≤ G^[11] g := (c_plus_8_le_C hG (entropy_subadditive hG (entropy_subadditive hG
      (entropy_subadditive hG h4 h_w0_le_iter) moller_character_formula) (h0 g le_rfl)) h1).trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g)
    have eq_sum_gamma : gamma_sum ≤ G^[17] g := by
      have hle : gamma_sum ≤ d * (4 * A * g * (4 * W₀ * d * g + 1) ^ d) := by
        refine (Finset.sum_le_card_nsmul (Finset.range d) Γ (4 * A * g * (4 * W₀ * d * g + 1) ^ d)
          fun j hj => ?_).trans_eq (by rw [Finset.card_range, smul_eq_mul])
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (Finset.mem_range.mp hj).le)
      exact hle.trans ((entropy_subadditive hG moller_character_formula (entropy_subadditive hG (entropy_subadditive hG (entropy_subadditive hG h4 h_a_le_iterated_g) (h0 g le_rfl))
        (two_pow_q_le_C hG h_iterate_bound_30 moller_character_formula))).trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g))
    have h_iterate_bound_7 : k₀ ≤ G^[19] g := iterate_bound_apply_g hG ((c_plus_8_le_C hG (iterate_upper_bound_transitivity_teichmuller_lift_construction hG
      (c_plus_8_le_C hG (h0 g le_rfl) (h0 g le_rfl)) (by norm_num : 1 ≤ 1) |>.trans' (by omega)) eq_sum_gamma).trans
      (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g))
    have h_k1_le_g_iter : K₁ ≤ G^[12] g := (c_plus_8_le_C hG transition_matrix_existence (entropy_subadditive hG moller_character_formula (c_plus_8_le_C hG (c_plus_8_le_C hG (c_plus_8_le_C hG
      (entropy_subadditive hG h2 h_iterate_bound_23) h_w0_le_iter) (entropy_subadditive hG m_ge_three h_w0_le_iter)) (factorial_le_iterate_succ_iterate_growth_coefficient hG m_ge_three)))).trans
      (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g)
    have h_k_le_iter : k' ≤ G^[25] g := (c_plus_8_le_C hG (c_plus_8_le_C hG (c_plus_8_le_C hG (c_plus_8_le_C hG (c_plus_8_le_C hG
      (c_plus_8_le_C hG h_iterate_bound_7 transition_matrix_existence) h2) h_t_sq_ge_9) eq_sum_gamma) h_iterate_bound_27) h_k1_le_g_iter).trans
      (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g)
    have h_card_eq_degree : Fintype.card (variable_index_type_number_field_p_adic_transfer α β (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)) ≤ G^[8] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      exact (c_plus_8_le_C hG (c_plus_8_le_C hG hα0 beta_ne_zero) (c_plus_8_le_C hG h4 (c_plus_8_le_C hG m_ge_three
        (entropy_subadditive hG m_ge_three (entropy_subadditive hG m_ge_three h2))))).trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g)
    have card_ge_two : Fintype.card (β ⊕ Bool ⊕ (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) ×
        (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)) ≤ G^[6] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
      exact (c_plus_8_le_C hG beta_ne_zero (c_plus_8_le_C hG h2 (entropy_subadditive hG m_ge_three m_ge_three))).trans
        (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g)
    have x_le_g_pow : X ≤ G^[30] g := (c_plus_8_le_C hG (c_plus_8_le_C hG (c_plus_8_le_C hG (c_plus_8_le_C hG (c_plus_8_le_C hG moller_character_formula
      h_card_eq_degree) card_ge_two) quadratic_form_real_part_nonnegativity) (c_plus_8_le_C hG moller_character_formula h1)) h_k_le_iter).trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g)
    have hR : R ≤ G^[40] g := (c_plus_8_le_C hG (c_plus_8_le_C hG (entropy_subadditive hG (entropy_subadditive hG h4 (h0 g le_rfl))
      (c_plus_8_le_C hG h_iterate_bound_19 h1)) (c_plus_8_le_C hG (entropy_subadditive hG (entropy_subadditive hG z_sub_x_ne_zero h_e_eq_zero) (two_pow_q_le_C hG moller_character_formula h2)) h1))
      (entropy_subadditive hG (c_plus_8_le_C hG h_iterate_bound_27 h1) (iterate_bound_apply_g hG x_le_g_pow))).trans
      (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g)
    have hj := h_level_relation_3.2 g
    rw [Function.iterate_one] at hj
    exact hR.trans ((iterate_le_bounded_iterate hG (by norm_num) g).trans hj)
  have h_r_nonneg : (0 : ℝ) < R := by positivity
  have h_matrix_eq : (R : ℝ) = 4 * g * (residue_norm_map + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * G X := by
    rw [hR]
    push_cast
    ring
  have h_rho_prime_pos : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le h_rho_prime_prop) (Nat.cast_nonneg _)
  set ρ : ℝ := 1 / R with hρ
  have h_delta_bound_3 : 0 < ρ := by positivity
  have hR₁ : (0 : ℝ) ≤ 4 * g * (residue_norm_map + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have h_remaining_14 : (0 : ℝ) ≤ (N₂ + 1) * G X := by positivity
  have rho_cont_diff : ρ ≤ 1 := by
    rw [hρ, div_le_one h_r_nonneg, h_matrix_eq]
    linarith
  have r_ge_four : (4 * g * (residue_norm_map + 1) : ℝ) ≤ R := by
    rw [h_matrix_eq]
    linarith
  have rho_le_bound_2 : ρ ≤ r / (4 * (residue_norm_map + 1)) := by
    rw [hρ, div_le_div_iff₀ h_r_nonneg (by positivity), one_mul]
    have h1 : r * (4 * g * (residue_norm_map + 1)) ≤ r * R := mul_le_mul_of_nonneg_left r_ge_four hr0.le
    have h2 := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 4 * (residue_norm_map + 1))
    linarith
  have jacobian_criterion_eq_ghost : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [h_matrix_eq]
    linarith
  have h_rho_le_wide_d : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ h_r_nonneg (by positivity), one_mul]
    have h1 : ((N₂ + 1) * G X : ℝ) ≤ R := by
      rw [h_matrix_eq]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h_rho_prime_pos.le
    have h3 := mul_le_mul_of_nonneg_left h_rho_prime_prop (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, main_thm theorem_b_approximate_element_in_ideal hG wide algebra short bound den num e u hn hg1
    (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) h_extend_scalars h_min_model h_find_spec hT hA partial_sum_bound hK₁ le_rfl
    k_pos h_delta_bound_3 rho_cont_diff rho_le_bound_2 jacobian_criterion_eq_ghost h_rho_le_wide_d⟩
  rw [hρ, mul_one_div, le_div_iff₀ h_r_nonneg, one_mul]
  exact_mod_cast h_smul_collinear

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
