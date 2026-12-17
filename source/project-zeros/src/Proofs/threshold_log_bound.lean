module
public import Proofs.diophantine_sieve_data
public import Proofs.sieve_constant_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open additive_combinatorics_sieve

set_option maxHeartbeats 800000 in
theorem exists_threshold_with_log_bound : ∀ (C₀ c : ℕ) (ϑ K B : ℝ), 0 < ϑ → 1 ≤ C₀ → 1 ≤ c → ∃ x₀ : ℝ, 1 ≤ x₀ ∧
    ∀ {ce : ℕ} {b₀ b a x : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {M : ℕ},
    x₀ ≤ x → sieve_bootstrap_existence.sieve_certificate_structure ce (c * ⌈b⌉₊) B x sc h → x ^ ϑ ≤ sc.n → (sc.n : ℝ) ≤ x ^ (0.95 : ℝ) →
    2 ≤ b₀ → b₀ ≤ b → a ≤ b → x ^ (-a) ≤ η → η ≤ x ^ (-(C₀ * b₀)) → (M : ℝ) ≤ x ^ b →
    partial_rref_form ce c C₀ B x (x ^ b₀) (x ^ b) sc h η M ∧
      K * Real.log x ^ 2 * Real.log (h * sc.T) ^ 2 ≤ sc.n := by
  intro C₀ c ϑ K B h_threshold_pos hC₀ hc
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 8 / ϑ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (|K| + 1) * (B ^ 2 + 1) * (D + 1) ^ 4 + 2 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  have hK1 : 1 ≤ |K| + 1 := by linarith [abs_nonneg K]
  have hB1 : 1 ≤ B ^ 2 + 1 := by linarith [sq_nonneg B]
  have hD1 : 1 ≤ (D + 1) ^ 4 := one_le_pow₀ (by linarith)
  have h_d_mul_d_inv : D ≤ (D + 1) ^ 4 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ D + 1) (by norm_num))
  have h_lin_form_bound : |B| ≤ B ^ 2 + 1 := by nlinarith [sq_abs B, abs_nonneg B]
  have hP0 : 0 ≤ (|K| + 1) * (B ^ 2 + 1) * (D + 1) ^ 4 := by positivity
  have valuation_compat : 2 ≤ R := by rw [hR]; linarith
  refine ⟨max (max 100 (20 * (|B| + 1))) (R ^ (8 / ϑ)),
    le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro ce b₀ b a x sc h η M hx hS hnl norm_sq_eq_3 hb₀ h_a1_plus_two_le_b hab h_eta_in_index h_ball_subset hM
  have beta_t_bound : 100 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxB : 20 * (|B| + 1) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxR : R ^ (8 / ϑ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have l_pos : 0 ≤ Real.log x := Real.log_nonneg hx1
  have l_x_prime_eq : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = x ^ (ϑ / 8) := ⟨_, rfl⟩
  have h_u_in_r : R ≤ u := by
    have h1 : (R ^ (8 / ϑ)) ^ (ϑ / 8) ≤ x ^ (ϑ / 8) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hxR (by positivity)
    rwa [← Real.rpow_mul (by linarith), show 8 / ϑ * (ϑ / 8) = 1 by field_simp, Real.rpow_one, ← hu] at h1
  have hu1 : 1 ≤ u := by linarith
  have h_lo : Real.log x ≤ D * u := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ (ϑ / 8) by positivity)
    rw [Real.log_rpow hx0, ← hu] at h1
    calc Real.log x = D * (ϑ / 8 * Real.log x) := by rw [hD]; field_simp
      _ ≤ D * u := mul_le_mul_of_nonneg_left (by linarith) hD0.le
  have h_x_pow_eq : x ^ ϑ = u ^ 8 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have h_succ_bound : u ^ 2 ≤ u ^ 8 := pow_le_pow_right₀ hu1 (by norm_num)
  have h_pow_le_pow_19 : u ^ 5 ≤ u ^ 8 := pow_le_pow_right₀ hu1 (by norm_num)
  have h_eight_m_sq : u ^ 8 ≤ sc.n := h_x_pow_eq ▸ hnl
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans hS.t_pow_le_h
  have h_mem_t : 0 < h * sc.T := by positivity
  have log_nonneg_12 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hceil : (2 : ℝ) ≤ ⌈b⌉₊ := le_trans (by linarith) (Nat.le_ceil b)
  have hk : ((c * ⌈b⌉₊ : ℕ) : ℝ) * Real.log (h * sc.T) ≤ Real.log sc.Y := by
    have h1 : (h * sc.T) ^ (c * ⌈b⌉₊) ≤ sc.Y := hS.lower_endpoint_bound.trans sc.lo_bounded_by_Y
    have h2 := Real.log_le_log (pow_pos h_mem_t _) h1
    rwa [Real.log_pow] at h2
  have h_y_b : Real.log sc.Y ≤ |B| * Real.log x :=
    hS.log_y_bound_4.trans (mul_le_mul_of_nonneg_right (le_abs_self B) l_pos)
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hcb : (c : ℝ) ≤ ((c * ⌈b⌉₊ : ℕ) : ℝ) := by
    push_cast; nlinarith
  have log_product_bound : c * Real.log (h * sc.T) ≤ |B| * Real.log x :=
    (mul_le_mul_of_nonneg_right hcb log_nonneg_12).trans (hk.trans h_y_b)
  have h_log_bound_51 : Real.log (h * sc.T) ≤ |B| * Real.log x :=
    (le_mul_of_one_le_left log_nonneg_12 hc1).trans log_product_bound
  have bl_nonneg : 0 ≤ |B| * Real.log x := mul_nonneg (abs_nonneg B) l_pos
  have h_bound_77 : |B| * D ≤ R := by
    have h1 : |B| * D ≤ (B ^ 2 + 1) * (D + 1) ^ 4 := mul_le_mul h_lin_form_bound h_d_mul_d_inv hD0.le (by positivity)
    have h2 : (B ^ 2 + 1) * (D + 1) ^ 4 ≤ (|K| + 1) * (B ^ 2 + 1) * (D + 1) ^ 4 := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hK1
    rw [hR]; linarith
  have h_log_bound_88 : |B| * Real.log x ≤ sc.n := by
    calc |B| * Real.log x ≤ |B| * (D * u) := mul_le_mul_of_nonneg_left h_lo (abs_nonneg B)
      _ = (|B| * D) * u := by ring
      _ ≤ u * u := mul_le_mul_of_nonneg_right (h_bound_77.trans h_u_in_r) (by linarith)
      _ = u ^ 2 := by ring
      _ ≤ sc.n := h_succ_bound.trans h_eight_m_sq
  have h_log_bound_13 : Real.log x ≤ 20 * x ^ (0.05 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ (0.05 : ℝ) by positivity)
    rw [Real.log_rpow hx0] at h1
    linarith
  have hx2 : x * x = x ^ (2 : ℕ) := by ring
  have h_sep : (sc.n : ℝ) * Real.log sc.Y ≤ x ^ (2 : ℕ) := by
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have hxx : x ^ (0.95 : ℝ) * x ^ (0.05 : ℝ) = x := by
      rw [← Real.rpow_add hx0]; norm_num
    calc (sc.n : ℝ) * Real.log sc.Y ≤ sc.n * (|B| * Real.log x) := mul_le_mul_of_nonneg_left h_y_b quadratic_form_real_part_nonnegativity
      _ ≤ x ^ (0.95 : ℝ) * (|B| * Real.log x) := mul_le_mul_of_nonneg_right norm_sq_eq_3 bl_nonneg
      _ ≤ x ^ (0.95 : ℝ) * (|B| * (20 * x ^ (0.05 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_log_bound_13 (abs_nonneg B)) (by positivity)
      _ = 20 * |B| * (x ^ (0.95 : ℝ) * x ^ (0.05 : ℝ)) := by ring
      _ = 20 * |B| * x := by rw [hxx]
      _ ≤ x * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
      _ = x ^ (2 : ℕ) := hx2
  have h_log_bound_9 : Real.log (h * sc.T) ≤ x ^ (2 : ℕ) := by
    rw [← hx2]
    calc Real.log (h * sc.T) ≤ |B| * Real.log x := h_log_bound_51
      _ ≤ |B| * x := mul_le_mul_of_nonneg_left l_x_prime_eq (abs_nonneg B)
      _ ≤ x * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
  have nested_product_bound_2 : ∀ {t : ℝ}, 2 ≤ t → x ^ (2 : ℕ) ≤ x ^ t := fun ht => by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hb_applied_2 := nested_product_bound_2 hb₀
  have h_trans_2 := nested_product_bound_2 (hb₀.trans h_a1_plus_two_le_b)
  have lam_ge_hundred : (100 : ℝ) ≤ x ^ (2 : ℕ) := by nlinarith
  have h_eta_pos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_eta_in_index
  have hcle : c ≤ c * ⌈b⌉₊ := Nat.le_mul_of_pos_right c (by exact_mod_cast (show (0 : ℝ) < ⌈b⌉₊ by linarith))
  have reduce_polynomial_identity_to_S : sieve_construction_estimates.threshold_conditions c (x ^ b) sc h η M :=
    { ge := lam_ge_hundred.trans h_trans_2
      pow_le := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        refine le_trans ?_ hS.sc_T_lower_bound
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
        push_cast
        rw [mul_comm b]; exact mul_le_mul_of_nonneg_left (Nat.le_ceil b) (by positivity)
      names := hM
      eta := by
        have h1 : η⁻¹ ≤ (x ^ (-a))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hx0 _) h_eta_in_index
        rw [Real.rpow_neg hx0.le, inv_inv] at h1
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hx1 hab)
      param_b_n_k_product := h_sep.trans h_trans_2
      hT := h_log_bound_9.trans h_trans_2
      coeff_at_shifted_index := h_eta_pos
      eta_le_s_neg_three := by
        refine h_ball_subset.trans (le_trans (Real.rpow_le_rpow_of_exponent_le hx1
          (show -((C₀ : ℝ) * b₀) ≤ -2 by
            have : (1 : ℝ) ≤ C₀ := by exact_mod_cast hC₀
            nlinarith)) ?_)
        rw [Real.rpow_neg hx0.le, Real.rpow_two, one_div]
        exact inv_anti₀ (by norm_num) (by nlinarith)
      h_threshold_8 := by
        have h1 : (2 : ℝ) ≤ sc.n := le_trans (by linarith) (((le_self_pow₀ hu1 (by norm_num)).trans h_eight_m_sq))
        exact_mod_cast h1 }
  refine ⟨⟨grid_index_bounds.predicate_monotone_in_c_grid_index_bounds hx1 hcle hS, reduce_polynomial_identity_to_S, lam_ge_hundred.trans hb_applied_2, Real.rpow_le_rpow_of_exponent_le hx1 h_a1_plus_two_le_b,
    h_eta_pos, ?_, h_sep.trans hb_applied_2, h_log_bound_9.trans hb_applied_2, log_product_bound.trans h_log_bound_88⟩, ?_⟩
  · rw [← Real.rpow_mul hx0.le, show b₀ * -(C₀ : ℝ) = -(C₀ * b₀) by ring]; exact h_ball_subset
  ·
    have hsq : Real.log (h * sc.T) ^ 2 ≤ (|B| * Real.log x) ^ 2 := pow_le_pow_left₀ log_nonneg_12 h_log_bound_51 2
    have analytic_coord_subalg : Real.log x ^ 4 ≤ (D * u) ^ 4 := pow_le_pow_left₀ l_pos h_lo 4
    have h_bound_97 : |K| * B ^ 2 * D ^ 4 ≤ R := by
      have h1 : |K| ≤ |K| + 1 := by linarith
      have h2 : B ^ 2 ≤ B ^ 2 + 1 := by linarith
      have h3 : D ^ 4 ≤ (D + 1) ^ 4 := pow_le_pow_left₀ hD0.le (by linarith) 4
      have h4 : |K| * B ^ 2 * D ^ 4 ≤ (|K| + 1) * (B ^ 2 + 1) * (D + 1) ^ 4 :=
        mul_le_mul (mul_le_mul h1 h2 (sq_nonneg B) (by positivity)) h3 (by positivity) (by positivity)
      rw [hR]; linarith
    have eta_in_interval : 0 ≤ u ^ 4 := by positivity
    calc K * Real.log x ^ 2 * Real.log (h * sc.T) ^ 2
        ≤ |K| * Real.log x ^ 2 * Real.log (h * sc.T) ^ 2 := by
          gcongr; exact le_abs_self K
      _ ≤ |K| * Real.log x ^ 2 * (|B| * Real.log x) ^ 2 := by gcongr
      _ = |K| * B ^ 2 * Real.log x ^ 4 := by rw [mul_pow, sq_abs]; ring
      _ ≤ |K| * B ^ 2 * (D * u) ^ 4 := by gcongr
      _ = (|K| * B ^ 2 * D ^ 4) * u ^ 4 := by ring
      _ ≤ R * u ^ 4 := mul_le_mul_of_nonneg_right h_bound_97 eta_in_interval
      _ ≤ u * u ^ 4 := mul_le_mul_of_nonneg_right h_u_in_r eta_in_interval
      _ = u ^ 5 := by ring
      _ ≤ sc.n := h_pow_le_pow_19.trans h_eight_m_sq

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence
