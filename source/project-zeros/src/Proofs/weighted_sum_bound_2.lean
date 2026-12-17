module

public import Proofs.discriminant_weighted_sum_bounds

@[expose] public section

namespace spectral_character_approximation.prime_sum_bounded_measurable

open additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem weighted_sum_inequality_bound {ι β : Type} [Fintype ι] [Fintype β]
    (a unit_ball_embedding quarter_min diophantine_approximation_property_matrix_quadratic_form_bounds W n e c : ι → ℝ) (pf em ms : β → ℝ)
    {type_d G T lq supported_by_K_only hx CC box_combined_bound β₀ rational_function_algebra term_uaveak Mf E efficient_domain_existence J : ℝ}
    (hFc : 0 < type_d) (hG : 1 ≤ G) (hhx : 0 < hx) (intro_hypothesis_4 : 0 ≤ CC) (hCB : 0 ≤ box_combined_bound)
    (beta_ne_zero : 0 ≤ β₀) (one_le_exp_beta : β₀ ≤ 1)
    (ha : ∀ k, 0 ≤ a k) (orthogonality_condition : ∀ k, 0 ≤ unit_ball_embedding k) (hbc : ∀ k, 0 ≤ quarter_min k) (hn : ∀ k, 0 ≤ n k)
    (he : ∀ k, 0 ≤ e k) (hc : ∀ k, 0 ≤ c k)
    (unit_ball_bound : ∀ k, a k * unit_ball_embedding k ≤ type_d ^ 2) (h_quarter_bound : ∀ k, quarter_min k ≤ box_combined_bound * unit_ball_embedding k)
    (hML : ∀ k, diophantine_approximation_property_matrix_quadratic_form_bounds k ≤ hx * e k)
    (theta_in_nonunits : ∑ b, pf b = type_d ^ 2 * rational_function_algebra) (hS : ∑ k, a k * (diophantine_approximation_property_matrix_quadratic_form_bounds k * W k) = hx * ∑ b, em b)
    (em_sum_decomposition : ∑ b, em b = type_d ^ 2 * term_uaveak + E) (hE : E ≤ ∑ k, a k * quarter_min k * n k * β₀ * e k * G)
    (hb_applied : ∑ b, em b * ms b ≤
      type_d ^ 2 * (term_uaveak * Mf) + ∑ k, a k * (unit_ball_embedding k + G ^ 2 * quarter_min k) * n k ^ 2 * β₀ ^ 2 * e k)
    (h_contradiction : efficient_domain_existence = ∑ k, a k * (unit_ball_embedding k + quarter_min k) * (n k ^ 2 * e k))
    (homogeneous_approx_4 : ∑ b, pf b ≤
      (∑ k, a k * (diophantine_approximation_property_matrix_quadratic_form_bounds k * W k * lq + unit_ball_embedding k * diophantine_approximation_property_matrix_quadratic_form_bounds k * n k ^ 2 * c k) + supported_by_K_only) / hx -
        lq * ∑ b, em b + ∑ b, (em b * ms b / G + T ^ 2 * em b) + CC * efficient_domain_existence + J) :
    rational_function_algebra ≤ term_uaveak * Mf / G + T ^ 2 * term_uaveak +
      ∑ k, (n k ^ 2 * e k * (c k + (1 + box_combined_bound) * (CC + G ^ 2)) + G * box_combined_bound * T ^ 2 * n k * e k) +
      (supported_by_K_only / hx + J) / type_d ^ 2 := by
  have h_min_spec : 0 < G := by linarith
  have zmod_two_2 : 0 < type_d ^ 2 := by positivity
  have hx_ne_zero : hx ≠ 0 := hhx.ne'
  have hN : ∑ k, a k * (diophantine_approximation_property_matrix_quadratic_form_bounds k * W k * lq + unit_ball_embedding k * diophantine_approximation_property_matrix_quadratic_form_bounds k * n k ^ 2 * c k) =
      lq * ∑ k, a k * (diophantine_approximation_property_matrix_quadratic_form_bounds k * W k) + ∑ k, a k * unit_ball_embedding k * diophantine_approximation_property_matrix_quadratic_form_bounds k * n k ^ 2 * c k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have left_cancellation_x : (∑ k, a k * (diophantine_approximation_property_matrix_quadratic_form_bounds k * W k * lq + unit_ball_embedding k * diophantine_approximation_property_matrix_quadratic_form_bounds k * n k ^ 2 * c k) + supported_by_K_only) / hx -
      lq * ∑ b, em b = (∑ k, a k * unit_ball_embedding k * diophantine_approximation_property_matrix_quadratic_form_bounds k * n k ^ 2 * c k) / hx + supported_by_K_only / hx := by
    rw [hN, hS]
    field_simp
    ring
  have hsplit : ∑ b, (em b * ms b / G + T ^ 2 * em b) =
      (∑ b, em b * ms b) / G + T ^ 2 * ∑ b, em b := by
    rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  have habc : ∀ k, a k * quarter_min k ≤ box_combined_bound * type_d ^ 2 := fun k => by
    linarith [mul_le_mul_of_nonneg_left (h_quarter_bound k) (ha k), mul_le_mul_of_nonneg_left (unit_ball_bound k) hCB]
  have hP : ∀ k, 0 ≤ n k ^ 2 * e k := fun k => mul_nonneg (pow_nonneg (hn k) 2) (he k)
  have hR : (∑ k, a k * unit_ball_embedding k * diophantine_approximation_property_matrix_quadratic_form_bounds k * n k ^ 2 * c k) / hx ≤ type_d ^ 2 * ∑ k, n k ^ 2 * e k * c k := by
    rw [div_le_iff₀ hhx, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : 0 ≤ a k * unit_ball_embedding k := mul_nonneg (ha k) (orthogonality_condition k)
    have h2 : 0 ≤ n k ^ 2 * c k := mul_nonneg (pow_nonneg (hn k) 2) (hc k)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hML k) h1) h2
    have h4 := mul_le_mul_of_nonneg_right (unit_ball_bound k) (mul_nonneg (mul_nonneg hhx.le (he k)) h2)
    linarith [h3, h4]
  have field_descent_to_valuation : 1 + G ^ 2 * box_combined_bound ≤ (1 + box_combined_bound) * G ^ 2 * G := by
    have g2 : 1 ≤ G ^ 2 := by nlinarith
    have eta2_over_eta3_cubed : G ^ 2 ≤ G ^ 2 * G := le_mul_of_one_le_right (by positivity) hG
    linarith [mul_le_mul_of_nonneg_left eta2_over_eta3_cubed hCB]
  have h_sum_bound_6 : (∑ k, a k * (unit_ball_embedding k + G ^ 2 * quarter_min k) * n k ^ 2 * β₀ ^ 2 * e k) / G ≤
      type_d ^ 2 * ∑ k, (1 + box_combined_bound) * G ^ 2 * (n k ^ 2 * e k) := by
    rw [div_le_iff₀ h_min_spec, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have hX : a k * (unit_ball_embedding k + G ^ 2 * quarter_min k) ≤ type_d ^ 2 * (1 + G ^ 2 * box_combined_bound) := by
      linarith [unit_ball_bound k, mul_le_mul_of_nonneg_left (habc k) (sq_nonneg G)]
    have h_log_height_nonneg_4 : 0 ≤ a k * (unit_ball_embedding k + G ^ 2 * quarter_min k) :=
      mul_nonneg (ha k) (add_nonneg (orthogonality_condition k) (mul_nonneg (sq_nonneg G) (hbc k)))
    have h_norm_sq : β₀ ^ 2 ≤ 1 := by nlinarith
    have s1 := mul_le_mul_of_nonneg_left h_norm_sq (mul_nonneg h_log_height_nonneg_4 (hP k))
    have s2 := mul_le_mul_of_nonneg_right hX (hP k)
    have main_theorem_chain_2_main_implication_chains := mul_le_mul_of_nonneg_left field_descent_to_valuation (mul_nonneg zmod_two_2.le (hP k))
    linarith [s1, s2, main_theorem_chain_2_main_implication_chains]
  have h_k_exists_2 : T ^ 2 * E ≤ type_d ^ 2 * ∑ k, G * box_combined_bound * T ^ 2 * n k * e k := by
    refine (mul_le_mul_of_nonneg_left hE (sq_nonneg T)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hQ : 0 ≤ T ^ 2 * n k * e k * G :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg T) (hn k)) (he k)) h_min_spec.le
    have q := mul_le_mul_of_nonneg_right (habc k) hQ
    have r := mul_le_mul_of_nonneg_left one_le_exp_beta (mul_nonneg (mul_nonneg (ha k) (hbc k)) hQ)
    linarith [q, r]
  have domain_existence_bound : CC * efficient_domain_existence ≤ type_d ^ 2 * ∑ k, CC * (1 + box_combined_bound) * (n k ^ 2 * e k) := by
    rw [h_contradiction, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hY : a k * (unit_ball_embedding k + quarter_min k) ≤ type_d ^ 2 * (1 + box_combined_bound) := by linarith [unit_ball_bound k, habc k]
    have := mul_le_mul_of_nonneg_right hY (mul_nonneg intro_hypothesis_4 (hP k))
    linarith [this]
  have em_ms_sum_bound : (∑ b, em b * ms b) / G ≤ type_d ^ 2 * (term_uaveak * Mf / G) +
      (∑ k, a k * (unit_ball_embedding k + G ^ 2 * quarter_min k) * n k ^ 2 * β₀ ^ 2 * e k) / G := by
    calc (∑ b, em b * ms b) / G
        ≤ (type_d ^ 2 * (term_uaveak * Mf) + ∑ k, a k * (unit_ball_embedding k + G ^ 2 * quarter_min k) * n k ^ 2 * β₀ ^ 2 * e k) / G :=
          (div_le_div_iff_of_pos_right h_min_spec).mpr hb_applied
      _ = _ := by ring
  have hsum : ∑ k, n k ^ 2 * e k * c k + ∑ k, (1 + box_combined_bound) * G ^ 2 * (n k ^ 2 * e k) +
      ∑ k, G * box_combined_bound * T ^ 2 * n k * e k + ∑ k, CC * (1 + box_combined_bound) * (n k ^ 2 * e k) =
      ∑ k, (n k ^ 2 * e k * (c k + (1 + box_combined_bound) * (CC + G ^ 2)) + G * box_combined_bound * T ^ 2 * n k * e k) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h_sum_eq_3 := congrArg (fun s => type_d ^ 2 * s) hsum
  have hl := homogeneous_approx_4
  rw [left_cancellation_x, hsplit, em_sum_decomposition] at hl
  have log_bound_8 : type_d ^ 2 * rational_function_algebra ≤ type_d ^ 2 * (term_uaveak * Mf / G + T ^ 2 * term_uaveak +
      ∑ k, (n k ^ 2 * e k * (c k + (1 + box_combined_bound) * (CC + G ^ 2)) + G * box_combined_bound * T ^ 2 * n k * e k)) +
      (supported_by_K_only / hx + J) := by
    rw [← theta_in_nonunits]
    linarith [hl, hR, em_ms_sum_bound, h_sum_bound_6, h_k_exists_2, domain_existence_bound, h_sum_eq_3]
  rw [← sub_le_iff_le_add', le_div_iff₀ zmod_two_2]
  linarith [log_bound_8]

theorem number_field_sum_bound (D : combinatorial_data_prime_sum_bounded_measurable F) (e : ι → F) (he : Function.Injective e)
    (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {ideal_witness K0 K : ℕ} {η β₀ x h lq group_action_orbit_separation CC box_combined_bound δ supported_by_K_only : ℝ}
    (h_theta_param_2 : discriminant_support_conditions D ideal_witness K0 η β₀) (hx : 1 < x) (hK : (K : ℝ) * η = Real.log x)
    (hs : ∀ k, start k + ideal_witness ≤ K) (hh : 0 < h) (orbit_separation_2 : 0 ≤ group_action_orbit_separation) (intro_hypothesis_4 : 0 ≤ CC) (hCB : 0 ≤ box_combined_bound)
    (hδ : 0 ≤ δ) (hnum : ∀ k, 1 ≤ num k)
    (h_rat_in_o : ∀ k, D.Q (num k) * D.power_bound_property (num k) ≤ Fintype.card F)
    (hB : ∀ k, (D.centralizer_extension (num k) : ℝ) ≤ box_combined_bound * D.power_bound_property (num k))
    (homogeneous_approx_4 : ∑ b, prime_expansion_integral (arith_frob_density L) K0 (Real.log x)
                          (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) b) ≤
        (∑ k, (Fintype.card F * D.Q (num k) : ℕ) *
            (exponential_decay_factor h η K (start k) ideal_witness *
                (∑ ν : Fin (D.power_bound_property (num k)) ⊕ Fin (D.centralizer_extension (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
                  grid_function_type.wt (grid_function_type.exists_J_prime_halved (galois_indexed_function L (D.g (num k)) (D.g' (num k)) (approximation_step_frobenius_approximation_convergence k) ν τ'))
                    η (num k) 0 ideal_witness) * lq +
              D.power_bound_property (num k) * exponential_decay_factor h η K (start k) ideal_witness * (num k : ℝ) ^ 2 *
                (group_action_orbit_separation * Real.log (num k) + δ * Real.log x)) + supported_by_K_only) / (h * x) -
          lq * ∑ b, weighted_integral_sum_spectral_character_approximation (Real.log x)
            (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) b) +
          ∑ b, (weighted_integral_sum_spectral_character_approximation (Real.log x)
              (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) b) *
              top_val (Real.log x)
                (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) b) /
                Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * weighted_integral_sum_spectral_character_approximation (Real.log x)
              (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) b)) +
          CC * ∑ n : extended_index_type_prime_sum_bounded_measurable D num, (num n.1 : ℝ) ^ 2 * Real.exp (-((start n.1 : ℝ) * η)) +
          Fintype.card (target_type D num) / Real.sqrt x) :
    prime_expansion_integral (arith_frob_density L) K0 (Real.log x) (define_auxiliary_function L D ideal_witness η approximation_step_frobenius_approximation_convergence num start) ≤
      weighted_integral_sum_spectral_character_approximation (Real.log x) (define_auxiliary_function L D ideal_witness η approximation_step_frobenius_approximation_convergence num start) *
          top_val (Real.log x) (define_auxiliary_function L D ideal_witness η approximation_step_frobenius_approximation_convergence num start) / Fintype.card (L ≃ₐ[ℚ] L) +
        Real.log x ^ 2 * weighted_integral_sum_spectral_character_approximation (Real.log x) (define_auxiliary_function L D ideal_witness η approximation_step_frobenius_approximation_convergence num start) +
        ∑ k, ((num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
            (group_action_orbit_separation * Real.log (num k) + δ * Real.log x +
              (1 + box_combined_bound) * (CC + Fintype.card (L ≃ₐ[ℚ] L) ^ 2)) +
          Fintype.card (L ≃ₐ[ℚ] L) * box_combined_bound * Real.log x ^ 2 * num k *
            Real.exp (-((start k : ℝ) * η))) +
        (supported_by_K_only / (h * x) + Fintype.card (target_type D num) / Real.sqrt x) / (Fintype.card F : ℝ) ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hT : 0 ≤ Real.log x := (Real.log_pos hx).le
  have beta_ne_zero : 0 ≤ β₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) h_theta_param_2.h_eta_pos_4.le) h_theta_param_2.weight_formula_mid_range
  have hFc : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hG : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.one_le_cast.mpr Fintype.card_pos
  obtain ⟨E, -, h_e_bounded, unique_good⟩ := sum_weighted_identity_with_error L D e he approximation_step_frobenius_approximation_convergence num start h_theta_param_2 hT
  refine weighted_sum_inequality_bound
    (fun k => ((Fintype.card F * D.Q (num k) : ℕ) : ℝ)) (fun k => (D.power_bound_property (num k) : ℝ))
    (fun k => (D.centralizer_extension (num k) : ℝ)) (fun k => exponential_decay_factor h η K (start k) ideal_witness)
    (fun k => ∑ ν : Fin (D.power_bound_property (num k)) ⊕ Fin (D.centralizer_extension (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
      grid_function_type.wt (grid_function_type.exists_J_prime_halved (galois_indexed_function L (D.g (num k)) (D.g' (num k)) (approximation_step_frobenius_approximation_convergence k) ν τ')) η (num k) 0 ideal_witness)
    (fun k => (num k : ℝ)) (fun k => Real.exp (-((start k : ℝ) * η)))
    (fun k => group_action_orbit_separation * Real.log (num k) + δ * Real.log x)
    (fun b => prime_expansion_integral (arith_frob_density L) K0 (Real.log x) (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) b))
    (fun b => weighted_integral_sum_spectral_character_approximation (Real.log x) (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) b)) (fun b => top_val (Real.log x) (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) b))
    (E := E) hFc hG (mul_pos hh hxpos) intro_hypothesis_4 hCB beta_ne_zero h_theta_param_2.h_beta_le_one
    (fun k => Nat.cast_nonneg _) (fun k => Nat.cast_nonneg _) (fun k => Nat.cast_nonneg _)
    (fun k => Nat.cast_nonneg _) (fun k => (Real.exp_pos _).le) ?_ ?_ hB ?_
    (fiber_sum_weighted_identity L D e he approximation_step_frobenius_approximation_convergence num start h_theta_param_2 (arith_frob_density L)) ?_ unique_good ?_ ?_ ?_ homogeneous_approx_4
  · intro k
    exact add_nonneg (mul_nonneg orbit_separation_2 (Real.log_nonneg (Nat.one_le_cast.mpr (hnum k))))
      (mul_nonneg hδ hT)
  · intro k
    have h1 : Fintype.card F * D.Q (num k) * D.power_bound_property (num k) ≤ Fintype.card F ^ 2 := by
      rw [mul_assoc, sq]
      exact Nat.mul_le_mul_left _ (h_rat_in_o k)
    exact_mod_cast h1
  · intro k
    unfold exponential_decay_factor
    have hxe : x = Real.exp ((K : ℝ) * η) := by rw [hK, Real.exp_log hxpos]
    rw [hxe, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hh.le
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) ideal_witness) h_theta_param_2.h_eta_pos_4.le]
  · rw [sum_expansion_integral_form L D e approximation_step_frobenius_approximation_convergence num start h_theta_param_2 (T := Real.log x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hw := fun (a : F) (r : Fin (D.Q (num k))) =>
      integral_substitution_log_x L D approximation_step_frobenius_approximation_convergence num start (h := h) h_theta_param_2 hxpos hK hs k a r
    conv_rhs => rw [Finset.mul_sum]; enter [2, a]; rw [Finset.mul_sum]
    simp only [← hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · refine h_e_bounded.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    push_cast
    ring
  · refine (second_moment_upper_bound L D e he approximation_step_frobenius_approximation_convergence num start h_theta_param_2 hT).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  · rw [index_reindexing_squared_exp_sum D num start η]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring

end spectral_character_approximation.prime_sum_bounded_measurable
