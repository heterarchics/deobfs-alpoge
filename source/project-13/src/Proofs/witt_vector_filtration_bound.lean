import Proofs.rational_function_construction
import Proofs.power_bound_estimates
import Proofs.diophantine_approx_main
import Proofs.bounded_gap_sequence

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework.V.number_field_p_adic_transfer (specialize)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent)
open bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_estimates_and_descent (eval_specialize_eq_map_eval_trivial)
open bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds.number_field_house_bounds (valuation_mul_number_field_house_bounds norm_le_sup_norm)
open bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main.polynomial_specialization_ball (specialize_commutes_with_ring_map unit_constant_coeff_nonzero)
open Fintype (card)

private theorem monotone_witt_vector_valuation_filtration_3 (growth_hierarchy_axioms_hold : good_function_property_number_field_approximation_and_witt_vectors) {b b' : ℕ} (h : b ≤ b') : step_three 0 1 b ≤ step_three 0 1 b' :=
  ((growth_hierarchy_axioms_hold 0).2.2 _ (growth_hierarchy_axioms_hold 0).1).1 _ _ _ _ le_rfl h

private theorem iterate_grow_dominates_power (growth_hierarchy_axioms_hold : good_function_property_number_field_approximation_and_witt_vectors) (b : ℕ) : b ≤ step_three 0 1 b :=
  ((growth_hierarchy_axioms_hold 0).2.2 _ (growth_hierarchy_axioms_hold 0).1).1 0 (9 ^ 1) b b (Nat.zero_le _) le_rfl

private theorem ambient_scheme_upper_bound (growth_hierarchy_axioms_hold : good_function_property_number_field_approximation_and_witt_vectors) (b : ℕ) : step_three 0 1 b ≤ (b + 2) ^ 11 ^ 18 := by
  have h := (growth_hierarchy_axioms_hold 0).2.1 (9 ^ 1) b
  have he : (0 + 11) ^ (2 * 9 ^ 1) = 11 ^ 18 := by norm_num
  rw [he, zero_add] at h
  exact h

theorem number_field_reduction_bound : implication_number_field_reduction_bound := by
  intro f_is_additive growth_hierarchy_axioms_hold cancel bound wide algebra γ α β κ _ _ _ _ den num ρ u n len y g hn hy hyg hden hnum hρ F _ _ J
    γ' c z τ M hP norm_lt_rho hγ' cubic_diophantine_bound_for_helper_fn
  have hy1 : 1 ≤ y := by omega
  have hg1 : 1 ≤ g := le_trans hy1 hyg
  set T := step_three 0 1 (2 * g + 4) with ht_def
  have hT : T ≤ (2 * g + 6) ^ 11 ^ 18 := ambient_scheme_upper_bound growth_hierarchy_axioms_hold _
  have h_threshold_le_t : step_three 0 1 g ≤ T := monotone_witt_vector_valuation_filtration_3 growth_hierarchy_axioms_hold (by omega)
  have analytic_approx : 2 * g + 4 ≤ T := iterate_grow_dominates_power growth_hierarchy_axioms_hold _
  set t := aux_expr_T_g T g with t_def
  set H := aux_expr_T_g_n T g n with h_height_def
  set cc := aux_expr_T_g_n_len T g n len with h_cc_def
  set k' := aux_expr_T_g_n_len_full T g n len with h_k'_def
  have h_k_prime_eq : k' = cc ^ 3 + t + 2 * g + 4 := rfl
  have htT : t = T * (g + 1) + g + 4 := rfl
  have h_def_eq : H = g * (g + t * (n * g + g + 1) + 1) := rfl
  have cc_def : cc = ((g + n + g + t + 2) * (H + 2) ^ len) ^ 10 := rfl
  have h_pow_bound_4 : ∀ a < len, H * (H + 2) ^ a ≤ k' := fun a ha => bound_aux_expr_g_n_pow_le_full T g n len ha
  have h_cc_plus_one_le : cc + 1 ≤ k' := aux_expr_plus_one_le_full T g n len
  have h_tower_bound_2 := tower_bound_specialized hT (n := n) (len := len) (by omega) (by omega) hyg hy1
  rw [← h_k'_def] at h_tower_bound_2
  clear_value k' cc H t
  have subordinate_pair_2 : step_three 0 1 g * (g + 1) ≤ T * (g + 1) := Nat.mul_le_mul_right _ h_threshold_le_t
  have h_linear_bound : 2 * g + 4 ≤ k' := by omega
  have t_le_k : t ≤ k' := by omega
  have h_threshold_bound_2 : step_three 0 1 g * (g + 1) + g ≤ k' := by omega
  have k_prime_lower : k' ≥ cc ^ 3 := by omega
  have h_k'_pos : 0 < k' := by omega
  have power_ineq_hy1 := specific_power_inequality hy1
  have hB1 : 1 ≤ (y + 2) ^ (2 * 10 ^ 19) := Nat.one_le_pow _ _ (by omega)
  beta_reduce at hP
  generalize (y + 2) ^ (2 * 10 ^ 19) = B at hP h_tower_bound_2 power_ineq_hy1 hB1
  have h_card_sum_bound : card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len ≤ 3 * y + 3 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_bool]
    omega
  have hWY := Nat.pow_le_pow_left
    (show card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len + 2 ≤ 3 * y + 3 + 2 by omega) (6 * 10 ^ 18)
  obtain ⟨ρW, h_wide_property, h_nondeg_jacobian_lift⟩ := wide ((α ⊕ β) ⊕ Bool) (Option (β ⊕ κ)) n (3 * len) k' hn h_k'_pos
  beta_reduce at h_wide_property h_nondeg_jacobian_lift
  generalize (card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len + 2) ^ (6 * 10 ^ 18) = n_exponent
    at h_wide_property h_nondeg_jacobian_lift hWY
  generalize (3 * y + 3 + 2) ^ (6 * 10 ^ 18) = integer_vector_equiv at h_tower_bound_2 power_ineq_hy1 hWY
  set ρ₀ : ℝ := 1 / ((g : ℝ) + 2) ^ B with rho_def_2
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hg2 : (1 : ℝ) ≤ (g : ℝ) + 2 := by linarith
  have q_pos_2 : (0 : ℝ) < ((g : ℝ) + 2) ^ B := pow_pos (by linarith) _
  have h_delta_bound_2 : 0 < ρ₀ := one_div_pos.2 q_pos_2
  have h_rho_le_half : ρ₀ ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have h2 : (g : ℝ) + 2 ≤ ((g : ℝ) + 2) ^ B := le_self_pow₀ hg2 (by omega)
    linarith
  obtain ⟨hJ1, h_second_component_4, h_obtain_mid, a0, ha0, h_a0_bound, hUle⟩ :=
    diophantine_approximation_main_witt_vector_valuation_filtration_3 f_is_additive cancel bound den num hden hB1 hP h_delta_bound_2 h_rho_le_half
  have j_squared_eq_neg_one : 0 < J := by linarith
  have k_nonneg : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
  have h_one_le_kp2 : (1 : ℝ) ≤ (k' : ℝ) + 2 := by linarith
  have hq_inv : (0 : ℝ) < ((k' : ℝ) + 2) ^ n_exponent := pow_pos (by linarith) _
  have h_rhow_pos : 0 < ρW := pos_of_mul_pos_right (by linarith) hq_inv.le
  have h_t_bound : (T : ℝ) * ((k' : ℝ) + 2) ^ integer_vector_equiv ≤ ((g : ℝ) + 2) ^ B := by exact_mod_cast h_tower_bound_2
  have h_closed_ball_prop : ((k' : ℝ) + 2) ^ n_exponent ≤ ((k' : ℝ) + 2) ^ integer_vector_equiv := pow_le_pow_right₀ h_one_le_kp2 hWY
  have valuation_subring_integral_2 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have h_t_rho_le : (T : ℝ) * ρ₀ ≤ ρW := by
    rw [rho_def_2, mul_one_div, div_le_iff₀ q_pos_2]
    have h1 : (T : ℝ) ≤ T * (((k' : ℝ) + 2) ^ n_exponent * ρW) := le_mul_of_one_le_right valuation_subring_integral_2 h_wide_property
    have h2 : (T : ℝ) * (((k' : ℝ) + 2) ^ n_exponent * ρW) ≤ T * ((k' : ℝ) + 2) ^ integer_vector_equiv * ρW := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_closed_ball_prop valuation_subring_integral_2) h_rhow_pos.le
    have h3 := mul_le_mul_of_nonneg_right h_t_bound h_rhow_pos.le
    linarith
  have h_one_le_t : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have rho_le_rho_w : ρ₀ ≤ ρW := le_trans (le_mul_of_one_le_left h_delta_bound_2.le h_one_le_t) h_t_rho_le
  set D := eval_split_vars_hom c (z ∘ Sum.inl) den with hd_def
  set U := 1 + a0 * D with submatrix_def
  set j_invariant_formula_sigma_embedding_derivations : (α ⊕ β) ⊕ Bool → 𝓞 F := Sum.elim z fun b => if b then U else a0 with h_sigma_def
  set τ' : (α ⊕ β) ⊕ Bool → ℝ := Sum.elim τ fun b => log_house (j_invariant_formula_sigma_embedding_derivations (.inr b)) / J with def_tau_prime
  have g_nonzero_tau : ∀ l, 0 ≤ τ l := fun l =>
    (mul_nonneg_iff_of_pos_right j_squared_eq_neg_one).1 ((nonneg_height_bound_monomial_system_2 _).trans (hP.size l).1)
  have hgt : (g : ℝ) ≤ t := by exact_mod_cast (show g ≤ t by omega)
  have t_le_k_prime : (t : ℝ) ≤ k' := by exact_mod_cast t_le_k
  have w_threshold_time : (step_three 0 1 g : ℝ) * (g + 1) + 4 ≤ t := by
    have h : step_three 0 1 g * (g + 1) + 4 ≤ t := by omega
    exact_mod_cast h
  have h_tau_bounds : ∀ l, 0 ≤ τ' l ∧ τ' l ≤ t := by
    rintro (l | _ | _)
    · exact ⟨g_nonzero_tau l, (hP.size l).2.trans hgt⟩
    · refine ⟨div_nonneg (nonneg_height_bound_monomial_system_2 _) j_squared_eq_neg_one.le, ?_⟩
      change log_house a0 / J ≤ t
      rw [div_le_iff₀ j_squared_eq_neg_one]
      have h3 : (3 : ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
      have h4 := mul_le_mul_of_nonneg_right h3 j_squared_eq_neg_one.le
      linarith
    · refine ⟨div_nonneg (nonneg_height_bound_monomial_system_2 _) j_squared_eq_neg_one.le, ?_⟩
      change log_house U / J ≤ t
      rw [div_le_iff₀ j_squared_eq_neg_one]
      exact hUle.trans (mul_le_mul_of_nonneg_right w_threshold_time j_squared_eq_neg_one.le)
  have h_log_house_bound_2 : ∀ l, log_house (j_invariant_formula_sigma_embedding_derivations l) ≤ τ' l * J ∧ τ' l ≤ k' := by
    rintro (l | b)
    · exact ⟨(hP.size l).1, (h_tau_bounds _).2.trans t_le_k_prime⟩
    · exact ⟨(div_mul_cancel₀ _ j_squared_eq_neg_one.ne').symm.le, (h_tau_bounds _).2.trans t_le_k_prime⟩
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = eval_split_vars_hom c (z ∘ Sum.inl) f := fun f =>
    eval_specialize_eq_map_eval_trivial γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have h_degree_bound_4 : ∀ i, (specialize c (rational_function_construction_witt_vector_valuation_filtration_3 den num ρ i)).totalDegree ≤ k' ∧
      (∀ a, log_house ((specialize c (rational_function_construction_witt_vector_valuation_filtration_3 den num ρ i)).coeff a) ≤ ρW * J) ∧
      eval j_invariant_formula_sigma_embedding_derivations (specialize c (rational_function_construction_witt_vector_valuation_filtration_3 den num ρ i)) = 0 := by
    intro i
    have hbq := bound γ ((α ⊕ β) ⊕ Bool) (rational_function_construction_witt_vector_valuation_filtration_3 den num ρ i) (2 * g + 4)
      (construction_degree_bound_witt_vector_valuation_filtration_3 den num ρ hden hnum hρ i)
    refine ⟨(hbq.1 _ c).trans h_linear_bound, fun a => ((hbq.2 F c (ρ₀ * J) h_second_component_4 hP.small).1 a).trans ?_, ?_⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_t_rho_le j_squared_eq_neg_one.le
    · rw [specialize_commutes_with_construction]
      apply construction_vanishes_under_conditions
      · intro l
        change eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) = eval (z ∘ Sum.inl) (specialize c (num l))
        rw [homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2]
        exact hP.rel l
      · intro i
        change eval (z ∘ Sum.inl) (specialize c (ρ i)) = 0
        rw [homogeneous_form_eval_diophantine_approximation_main_2]
        exact norm_lt_rho i
      · change U = 1 + a0 * eval (z ∘ Sum.inl) (specialize c den)
        rw [homogeneous_form_eval_diophantine_approximation_main_2]
  have h_gap_ineq := bounded_gap_sequence_inequality (H := H) (c := cc) (t₀ := t * (n * g + g + 1)) j_squared_eq_neg_one hg1 h_def_eq
    (by omega) h_pow_bound_4 h_cc_plus_one_le γ' (fun j => normalized_norm (j_invariant_formula_sigma_embedding_derivations (if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)))
    (fun a ha => by
      have h1 : (3 * a + 1) % 3 = 1 := by omega
      have h2 : (3 * a + 1) / 3 = a := by omega
      simp only [h1, h2, ↓reduceIte]
      refine ⟨(hγ' a ha).1, (hγ' a ha).2, ?_⟩
      change normalized_norm (z (.inl (u a))) ≤ g * J
      exact (norm_le_sup_norm _).trans ((hP.size _).1.trans (mul_le_mul_of_nonneg_right (hP.size _).2 j_squared_eq_neg_one.le)))
    (fun j _ hj => by
      simp only [hj, ↓reduceIte]
      exact h_a0_bound)
  have omega1_relation : M * D ≠ 0 := mul_ne_zero hP.modulus.1 hP.positive_det_nonzero_entry
  have place_log_norm_bound : normalized_norm (M * D) ≤ k' * J := by
    rw [valuation_mul_number_field_house_bounds hP.modulus.1 hP.positive_det_nonzero_entry]
    have h1 := hP.modulus.2
    have h2 := (norm_le_sup_norm D).trans h_obtain_mid
    have h3 : ((step_three 0 1 g * (g + 1) + g : ℕ) : ℝ) ≤ k' := by exact_mod_cast h_threshold_bound_2
    push_cast at h3
    have h4 := mul_le_mul_of_nonneg_right h3 j_squared_eq_neg_one.le
    have h5 : (step_three 0 1 g : ℝ) * ((g + 1) * J) + g * J = ((step_three 0 1 g : ℝ) * (g + 1) + g) * J := by ring
    linarith
  have h_sq_bound_2 : height_bound_function_number_field_height_approximation n_exponent F ≤ ρW * J :=
    (((f_is_additive F).2 n_exponent).2.2 B (hWY.trans power_ineq_hy1)).trans (hP.lift_scale_factor.trans (mul_le_mul_of_nonneg_right rho_le_rho_w j_squared_eq_neg_one.le))
  obtain ⟨p, hp, σ, hunit, hkp, obtain_witness_3⟩ := h_nondeg_jacobian_lift F J j_invariant_formula_sigma_embedding_derivations (fun i => specialize c (rational_function_construction_witt_vector_valuation_filtration_3 den num ρ i))
    (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
    (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else cc + 1) τ'
    (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ' (j / 3) + (t * (n * g + g + 1) : ℕ) else cc)
    (M * D) h_sq_bound_2 h_log_house_bound_2 h_degree_bound_4 h_gap_ineq omega1_relation place_log_norm_bound
  have := hp
  have h_dual_deriv : IsUnit (σ D) := isUnit_of_dvd_unit (map_dvd σ (dvd_mul_left D M)) hunit
  have h_mul_vec_zero : IsUnit (σ M) := isUnit_of_dvd_unit (map_dvd σ (dvd_mul_right M D)) hunit
  have hL := cubic_diophantine_bound_for_helper_fn p σ (lt_of_le_of_lt (by omega) hkp) h_mul_vec_zero
  have h_eval_specialize_eq : ∀ f, eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) f) = σ (eval_split_vars_hom c (z ∘ Sum.inl) f) := fun f =>
    eval_specialize_eq_map_eval_trivial γ α _ _ σ c (z ∘ Sum.inl) f
  have map_specialize_eq : (fun i => MvPolynomial.map σ (specialize c (rational_function_construction_witt_vector_valuation_filtration_3 den num ρ i))) =
      extended_polynomial_system (specialize (σ ∘ c) den) (fun l => specialize (σ ∘ c) (num l)) (fun i => specialize (σ ∘ c) (ρ i)) :=
    funext fun i => by rw [specialize_commutes_with_ring_map, specialize_commutes_with_construction]
  rw [map_specialize_eq] at obtain_witness_3
  have h_homogeneous_in_set : ∀ i, eval (fun l => σ (j_invariant_formula_sigma_embedding_derivations l))
      (extended_polynomial_system (specialize (σ ∘ c) den) (fun l => specialize (σ ∘ c) (num l))
        (fun i => specialize (σ ∘ c) (ρ i)) i) = 0 := by
    apply construction_vanishes_under_conditions
    · intro l
      change eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) den) * σ (z (.inr l)) =
        eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) (num l))
      rw [h_eval_specialize_eq, h_eval_specialize_eq, ← map_mul, hP.rel l]
    · intro i
      change eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) (ρ i)) = 0
      rw [h_eval_specialize_eq, norm_lt_rho i, map_zero]
    · change σ U = 1 + σ a0 * eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) den)
      rw [h_eval_specialize_eq, submatrix_def, map_add, map_one, map_mul]
  have house_zero_eq_zero_house_function_and_theta_polynomials := algebra g n g H len t cc hn cc_def k' k_prime_lower p α β κ (specialize (σ ∘ c) den)
    (fun l => specialize (σ ∘ c) (num l)) (fun i => specialize (σ ∘ c) (ρ i)) u τ' γ'
    ((bound γ α den g hden).1 _ _) (fun l => (bound γ α (num l) g (hnum l)).1 _ _)
    (fun i => (bound γ α (ρ i) g (hρ i)).1 _ _) h_tau_bounds hL (fun l => σ (j_invariant_formula_sigma_embedding_derivations l)) h_homogeneous_in_set obtain_witness_3
  have hD : eval (fun l => σ (j_invariant_formula_sigma_embedding_derivations (.inl (.inl l)))) (specialize (σ ∘ c) den) = σ D := h_eval_specialize_eq den
  rw [hD] at house_zero_eq_zero_house_function_and_theta_polynomials
  exact unit_constant_coeff_nonzero h_dual_deriv house_zero_eq_zero_house_function_and_theta_polynomials

end bounded_height_framework.witt_vector_valuation_filtration
