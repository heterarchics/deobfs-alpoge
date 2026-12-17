module

public import Proofs.shear_matrix_equidistribution

@[expose] public section

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.multivariate_growth_bound.flow_structure

def feasibility_conditions_feasible_parameter_existence (C₀ T h Θ Λ r M L R sign_order_encard_bounds o S σ ϖ : ℝ) (K : ℕ) (Q u X Y : ℝ) : Prop :=
  (Q = Θ ^ K) ∧ (u = T ^ ((1 : ℝ) / 10)) ∧
  (X = 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T)) ∧ (Y = h * T ^ 6) ∧ (1000 ≤ K) ∧
  (1 ≤ Θ) ∧ (0 < T) ∧ (1 ≤ T) ∧ (0 < r) ∧ (0 ≤ C₀) ∧ (Θ ^ 2 ≤ Q) ∧ ((10 : ℝ) ^ 6 ≤ Q) ∧ (0 < Q) ∧
  (1 ≤ Q) ∧ (100 * Θ ≤ Q) ∧ (∀ n : ℕ, n ≤ 10000 → Q ^ n ≤ T) ∧ (∀ a b : ℕ, a ≤ b → Q ^ a ≤ Q ^ b) ∧
  (∀ (k : ℕ) (c : ℝ), c ≤ 10 ^ 6 → c * Q ^ k ≤ Q ^ (k + 1)) ∧ (Q ≤ T) ∧ (T ^ 10 ≤ h) ∧ (0 < h) ∧
  (1 ≤ h) ∧ (0 < T⁻¹) ∧ (T⁻¹ ≤ 1) ∧ (0 < ϖ) ∧ (ϖ ≤ h) ∧ (T ≤ ϖ) ∧ (1 ≤ ϖ) ∧ (0 < 1 / ϖ) ∧
  (1 / ϖ ≤ T⁻¹) ∧ (ϖ * (1 / ϖ) = 1) ∧ (0 < u) ∧ (Q ^ 1000 ≤ u) ∧ (1 ≤ u) ∧ (u ≤ T) ∧ (0 < u⁻¹) ∧
  (u * u⁻¹ = 1) ∧ (u⁻¹ ≤ 1) ∧ (T⁻¹ ≤ u⁻¹) ∧ (o ≤ u⁻¹) ∧ (T ^ (-(9 / 10 : ℝ)) = u * T⁻¹) ∧
  (∀ n : ℕ, n ≤ 1000 → Q ^ n * u⁻¹ ≤ 1) ∧ (1 ≤ Real.log T) ∧ (1 ≤ h * T) ∧ (Real.log T ≤ Θ) ∧
  (Real.log S = 3 * Real.log (h * T)) ∧ (0 ≤ Real.log S) ∧ (Real.log S ≤ 3 * Q) ∧ (0 ≤ M * L) ∧
  (M * L ≤ Θ ^ 2) ∧ (0 ≤ Real.sqrt (M * L)) ∧ (Real.sqrt (M * L) ^ 2 = M * L) ∧
  (1 ≤ Real.sqrt (M * L)) ∧ (Real.sqrt (M * L) ≤ Θ) ∧ (1 ≤ σ) ∧ (σ ≤ Q) ∧ (σ ≤ T) ∧
  (Real.log (σ / T⁻¹) = Real.log σ + Real.log T) ∧ (0 ≤ Real.log σ) ∧ (Real.log σ ≤ Real.log T) ∧
  (0 ≤ Real.log (σ / T⁻¹)) ∧ (1 + Real.log (σ / T⁻¹) ≤ Q) ∧ (1 ≤ r ^ 2) ∧ (r ≤ r ^ 2) ∧
  (0 ≤ Real.sqrt (M * L) * Real.log T) ∧ (X * ϖ ≤ sign_order_encard_bounds) ∧ (R ≤ Q) ∧ (C₀ ≤ Q) ∧ (0 < sign_order_encard_bounds) ∧
  (sign_order_encard_bounds ≤ Q * ϖ) ∧ (sign_order_encard_bounds / ϖ ≤ Q) ∧ (0 ≤ sign_order_encard_bounds / ϖ) ∧ (0 ≤ Real.log (6 * sign_order_encard_bounds)) ∧
  (Real.log (6 * sign_order_encard_bounds) ≤ 3 * Q) ∧ (sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ ≤ 3 * Q ^ 2) ∧
  (0 ≤ sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ) ∧ (0 ≤ Real.sqrt r) ∧ (1 ≤ Real.sqrt r) ∧ (Real.sqrt r ≤ r) ∧
  (Real.sqrt (r ^ 3) = r * Real.sqrt r) ∧ (1 ≤ r * Real.sqrt r) ∧ (r * Real.sqrt r ≤ Q ^ 2) ∧
  ((r * Real.sqrt r) ^ 2 = r ^ 3) ∧ (0 < T ^ 6) ∧ (1 ≤ T ^ 6) ∧ (0 ≤ Y) ∧ (h * T ≤ Y) ∧
  (T ^ 6 ≤ Y) ∧ (h ≤ Y) ∧ (1 ≤ Y) ∧ (S = h ^ 3 * T ^ 3) ∧ (Q ^ 11 * Y ≤ S / 10 ^ 9) ∧ (T ≤ S) ∧
  (T ^ 8 ≤ S) ∧ ((10 : ℝ) ^ 9 ≤ T) ∧ (S ^ 140 ≤ Λ)

theorem std_consequences (C₀ T h Θ Λ r M L R sign_order_encard_bounds o S σ ϖ : ℝ) (K : ℕ) (h_compact_covering : K = ⌈1000 * C₀⌉₊ + 1) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (h_scaled_bound_le_threshold : Θ ^ (10000 * K) ≤ T) (height_product_bound : T ^ (10000 * K) ≤ h) (hΛ : (h * T) ^ (10000 * K) ≤ Λ)
    (h_mem_t : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r) (hrM : r + 1 ≤ M) (h_card_bound_59 : M ≤ Θ) (complexification_tensor_lift : 1 ≤ L) (h_log_neg_2 : L ≤ Θ)
    (h_remaining_23 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ sign_order_encard_bounds)
    (h_extra_15 : sign_order_encard_bounds ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hR : 1 ≤ R) (h_eq_image : o ≤ T ^ (-(6 / 10 : ℝ)))
    (hSd : S = (h * T) ^ 3) (sigma_threshold : σ = Real.sqrt (M * L) + 1) (varpi_def : ϖ = 2 / 5 * h) :
    ∃ Q u X Y : ℝ, feasibility_conditions_feasible_parameter_existence C₀ T h Θ Λ r M L R sign_order_encard_bounds o S σ ϖ K Q u X Y := by
  have hK1 : 1000 * C₀ ≤ (K : ℝ) := by
    have := Nat.le_ceil (1000 * C₀); rw [h_compact_covering]; push_cast; linarith
  have hK : 1000 ≤ K := by exact_mod_cast (show (1000 : ℝ) ≤ K by linarith)
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have hr0 : 0 < r := by linarith
  have valuation_compat_3 : 0 ≤ C₀ := by linarith
  obtain ⟨Q, hq_exists⟩ : ∃ Q : ℝ, Q = Θ ^ K := ⟨_, rfl⟩
  have mf_height_exponent_bound : Θ ^ 2 ≤ Q := by rw [hq_exists]; exact pow_le_pow_right₀ h_defect_lower_bound (by omega)
  have theta_cubed_bound : Θ ^ 3 ≤ Q := by rw [hq_exists]; exact pow_le_pow_right₀ h_defect_lower_bound (by omega)
  have lam_ge_hundred : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := by gcongr
  have h_entropy_bound_6 : (10 : ℝ) ^ 6 ≤ Q := by norm_num at lam_ge_hundred ⊢; linarith
  have h_log_height_nonneg_2 : 0 < Q := by linarith
  have h_q_plus_one_bound : 1 ≤ Q := by linarith
  have h_theta_le_q_2 : 100 * Θ ≤ Q := by
    linarith [mf_height_exponent_bound, mul_le_mul_of_nonneg_right hΘ (by linarith : (0 : ℝ) ≤ Θ)]
  have pair_second_component : Q ^ 10000 ≤ T := by rw [hq_exists, ← pow_mul, Nat.mul_comm]; exact h_scaled_bound_le_threshold
  have hQp : ∀ n : ℕ, n ≤ 10000 → Q ^ n ≤ T := fun n hn => (pow_le_pow_right₀ h_q_plus_one_bound hn).trans pair_second_component
  have prime_le_pb : ∀ a b : ℕ, a ≤ b → Q ^ a ≤ Q ^ b := fun a b hab => pow_le_pow_right₀ h_q_plus_one_bound hab
  have hQs : ∀ (k : ℕ) (c : ℝ), c ≤ 10 ^ 6 → c * Q ^ k ≤ Q ^ (k + 1) := fun k c hc => by
    rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left (hc.trans h_entropy_bound_6) (pow_pos h_log_height_nonneg_2 k).le]
  have h_q_le_t : Q ≤ T := by simpa using hQp 1 (by norm_num)
  have h_pow_le_h : T ^ 10 ≤ h := (pow_le_pow_right₀ analytic_approx (by omega)).trans height_product_bound
  have t_le_h : T ≤ h := (le_self_pow₀ analytic_approx (by norm_num)).trans h_pow_le_h
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have norm_le_one_2 : 1 ≤ h := by linarith
  have height_of_finite_family_nonneg : 0 < T⁻¹ := inv_pos.2 valuation_subring_integral
  have htT : T * T⁻¹ = 1 := mul_inv_cancel₀ valuation_subring_integral.ne'
  have height_eq_one_when_in_ring : T⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right analytic_approx height_of_finite_family_nonneg.le]
  have h_varpi_ne_zero : 0 < ϖ := by rw [varpi_def]; linarith
  have varpi_le_h : ϖ ≤ h := by rw [varpi_def]; linarith
  have h_sc_bound_2 : T ≤ ϖ := by
    rw [varpi_def]
    have : T ^ 2 ≤ T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hT valuation_subring_integral.le]
  have deficiency_eq_one : 1 ≤ ϖ := by linarith
  have h_obtained_6 : 0 < 1 / ϖ := one_div_pos.2 h_varpi_ne_zero
  have h_submodule_pow_le : 1 / ϖ ≤ T⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le valuation_subring_integral h_sc_bound_2
  have h_inv_mul_2 : ϖ * (1 / ϖ) = 1 := mul_one_div_cancel h_varpi_ne_zero.ne'
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = T ^ ((1 : ℝ) / 10) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hud]; exact Real.rpow_pos_of_pos valuation_subring_integral _
  have coeff_zero_prod_2 : u ^ 10 = T := by
    rw [hud, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have q_rewrite : Q ^ 1000 ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) hu0.le ?_
    rw [coeff_zero_prod_2, ← pow_mul]; exact hQp _ (by norm_num)
  have hu1 : 1 ≤ u := (one_le_pow₀ h_q_plus_one_bound).trans q_rewrite
  have hu_basis : u ≤ T := by rw [← coeff_zero_prod_2]; exact le_self_pow₀ hu1 (by norm_num)
  have h_inv_pos_3 : 0 < u⁻¹ := inv_pos.2 hu0
  have h_u_le_pow13 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
  have inv_u_le_one : u⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hu1 h_inv_pos_3.le]
  have htu : T⁻¹ ≤ u⁻¹ := by
    have := one_div_le_one_div_of_le hu0 hu_basis; rwa [one_div, one_div] at this
  have height_bounded_of_strict : o ≤ u⁻¹ := by
    refine h_eq_image.trans ?_
    rw [hud, ← Real.rpow_neg valuation_subring_integral.le]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_pow_eq_4 : T ^ (-(9 / 10 : ℝ)) = u * T⁻¹ := by
    rw [hud, ← Real.rpow_neg_one, ← Real.rpow_add valuation_subring_integral]; congr 1; norm_num
  have q_pow_n_inv_le_one : ∀ n : ℕ, n ≤ 1000 → Q ^ n * u⁻¹ ≤ 1 := fun n hn => by
    rw [← h_u_le_pow13]; exact mul_le_mul_of_nonneg_right ((prime_le_pb n 1000 hn).trans q_rewrite) h_inv_pos_3.le
  have log_t_ge_one : 1 ≤ Real.log T := by
    have h1 : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have one_le_ht : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have h_u_exists : Real.log T ≤ Θ := (Real.log_le_log valuation_subring_integral (le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2)).trans h_mem_t
  have hlh : Real.log h ≤ Θ := (Real.log_le_log height_bound_with_discriminant_height_and_lattice_definitions (le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions.le analytic_approx)).trans h_mem_t
  have h_large_prime : Real.log S = 3 * Real.log (h * T) := by rw [hSd, Real.log_pow]; norm_num
  have log_nonneg_12 : 0 ≤ Real.log (h * T) := Real.log_nonneg one_le_ht
  have h_log_s_nonneg : 0 ≤ Real.log S := by rw [h_large_prime]; linarith
  have h_log_bound_19 : Real.log S ≤ 3 * Q := by rw [h_large_prime]; linarith
  have ml_nonneg : 0 ≤ M * L := mul_nonneg (by linarith) (by linarith)
  have seminorm_axioms : 1 ≤ M * L := one_le_mul_of_one_le_of_one_le (by linarith) complexification_tensor_lift
  have mul_le_sq : M * L ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul h_card_bound_59 h_log_neg_2 (by linarith) (by linarith)
  have hs0 : 0 ≤ Real.sqrt (M * L) := Real.sqrt_nonneg _
  have pfaffian_as_determinant_of_submatrix : Real.sqrt (M * L) ^ 2 = M * L := Real.sq_sqrt ml_nonneg
  have hs1 : 1 ≤ Real.sqrt (M * L) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt seminorm_axioms
  have h_support_subset_7 : Real.sqrt (M * L) ≤ Θ := (Real.sqrt_le_sqrt mul_le_sq).trans_eq (Real.sqrt_sq (by linarith))
  have hσ1 : 1 ≤ σ := by rw [sigma_threshold]; linarith
  have h_alg_indep_ext : σ ≤ Q := by rw [sigma_threshold]; linarith
  have threshold_x : σ ≤ T := by linarith
  have is_homogeneous : Real.log (σ / T⁻¹) = Real.log σ + Real.log T := by
    rw [div_inv_eq_mul, Real.log_mul (by linarith : (0 : ℝ) < σ).ne' valuation_subring_integral.ne']
  have h_log_nonneg_13 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have log_sigma_le : Real.log σ ≤ Real.log T := Real.log_le_log (by linarith) threshold_x
  have h_lam_nonneg : 0 ≤ Real.log (σ / T⁻¹) := by rw [is_homogeneous]; linarith
  have log_bound_44 : 1 + Real.log (σ / T⁻¹) ≤ Q := by rw [is_homogeneous]; linarith
  have norm_inv_two_real_le_one : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have entropy_subadditive_bound : r ≤ r ^ 2 := le_self_pow₀ hr (by norm_num)
  have h_sqrt_log_nonneg : 0 ≤ Real.sqrt (M * L) * Real.log T := mul_nonneg hs0 (by linarith)
  obtain ⟨X, h_deriv_continuous⟩ : ∃ X : ℝ, X = 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) :=
    ⟨_, rfl⟩
  rw [← h_deriv_continuous] at h_remaining_23
  obtain ⟨E, disc_formula⟩ : ∃ E : ℝ, E = Θ ^ (1000 * C₀) := ⟨_, rfl⟩
  rw [← disc_formula] at h_extra_15
  have h_adjoin_le_q : E ≤ Q := by
    rw [disc_formula, hq_exists, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound hK1
  have h_x_times_varpi : X * ϖ ≤ sign_order_encard_bounds := by rw [varpi_def]; exact h_remaining_23
  have h_sign_order_le : sign_order_encard_bounds ≤ ϖ * E := by rw [varpi_def]; exact h_extra_15
  have hXE : X ≤ E := by
    by_contra hc; push_neg at hc; have := mul_lt_mul_of_pos_right hc h_varpi_ne_zero; linarith
  have hA : 1000 ≤ 1000 * C₀ * r ^ 2 := by
    have := one_le_mul_of_one_le_of_one_le hC₀ norm_inv_two_real_le_one; linarith
  have hXR : 1000 * R ≤ X := by
    rw [h_deriv_continuous]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2 - 1000) (by linarith : (0 : ℝ) ≤ R),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2) h_sqrt_log_nonneg]
  have hXC : 1000 * C₀ ≤ X := by
    rw [h_deriv_continuous]
    have h1 : 1 ≤ r ^ 2 * R := one_le_mul_of_one_le_of_one_le norm_inv_two_real_le_one hR
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1000 * C₀),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2) h_sqrt_log_nonneg]
  have rational_submodule_ext : R ≤ Q := by linarith
  have c0_le_q : C₀ ≤ Q := by linarith
  have h_scaled_varpi_bound : 1000 * ϖ ≤ X * ϖ := mul_le_mul_of_nonneg_right (by linarith) h_varpi_ne_zero.le
  have h_height_nonneg_3 : 0 < sign_order_encard_bounds := by linarith
  have sign_order_bound : sign_order_encard_bounds ≤ Q * ϖ := by linarith [mul_le_mul_of_nonneg_left h_adjoin_le_q h_varpi_ne_zero.le]
  have h_div_le_q : sign_order_encard_bounds / ϖ ≤ Q := (div_le_iff₀ h_varpi_ne_zero).2 sign_order_bound
  have h_sign_nonneg : 0 ≤ sign_order_encard_bounds / ϖ := div_nonneg h_height_nonneg_3.le h_varpi_ne_zero.le
  have h_tower : 0 ≤ Real.log (6 * sign_order_encard_bounds) := Real.log_nonneg (by linarith)
  have h_log_bound_75 : Real.log (6 * sign_order_encard_bounds) ≤ 3 * Q := by
    have h1 : 6 * sign_order_encard_bounds ≤ h * Q ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left varpi_le_h h_log_height_nonneg_2.le,
        mul_nonneg (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le h_log_height_nonneg_2.le) (by linarith : (0 : ℝ) ≤ Q - 6)]
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_mul height_bound_with_discriminant_height_and_lattice_definitions.ne' (pow_pos h_log_height_nonneg_2 2).ne', Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos h_log_height_nonneg_2
    push_cast at h2
    linarith
  have log_bound_inequality : sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ ≤ 3 * Q ^ 2 := by
    have a1 : sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ = sign_order_encard_bounds / ϖ * Real.log (6 * sign_order_encard_bounds) := by ring
    have a2 : sign_order_encard_bounds / ϖ * Real.log (6 * sign_order_encard_bounds) ≤ Q * (3 * Q) := mul_le_mul h_div_le_q h_log_bound_75 h_tower h_log_height_nonneg_2.le
    linarith
  have h_sign_order_bound : 0 ≤ sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ := div_nonneg (mul_nonneg h_height_nonneg_3.le h_tower) h_varpi_ne_zero.le
  have h_sum_pos : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have h_sum_le_twice : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
  have sqrt_ge_one : 1 ≤ Real.sqrt r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hr
  have sqrt_le_self_3 : Real.sqrt r ≤ r := (Real.sqrt_le_sqrt entropy_subadditive_bound).trans_eq (Real.sqrt_sq hr0.le)
  have h_cubic_identity_2 : Real.sqrt (r ^ 3) = r * Real.sqrt r := by
    rw [show r ^ 3 = r ^ 2 * r by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hr0.le]
  have h_sqrt_bound_13 : 1 ≤ r * Real.sqrt r := one_le_mul_of_one_le_of_one_le hr sqrt_ge_one
  have h_sqrt_bound_7 : r * Real.sqrt r ≤ Q ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) h_sum_pos h_log_height_nonneg_2.le
  have h_sqrt_r_sq : (r * Real.sqrt r) ^ 2 = r ^ 3 := by rw [mul_pow, h_sum_le_twice]; ring
  obtain ⟨Y, h_diff_at_4⟩ : ∃ Y : ℝ, Y = h * T ^ 6 := ⟨_, rfl⟩
  have valuation_power_ratio_2 : 0 < T ^ 6 := pow_pos valuation_subring_integral 6
  have one_le_pow_t : 1 ≤ T ^ 6 := one_le_pow₀ analytic_approx
  have log_height_nonneg : 0 ≤ Y := by rw [h_diff_at_4]; exact (mul_pos height_bound_with_discriminant_height_and_lattice_definitions valuation_power_ratio_2).le
  have h_ht_le_y : h * T ≤ Y := by
    rw [h_diff_at_4]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ analytic_approx (by norm_num)) height_bound_with_discriminant_height_and_lattice_definitions.le
  have t_pow_le_y : T ^ 6 ≤ Y := by rw [h_diff_at_4]; exact le_mul_of_one_le_left valuation_power_ratio_2.le norm_le_one_2
  have h_denom_bound_2 : h ≤ Y := by rw [h_diff_at_4]; exact le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions.le one_le_pow_t
  have h_r_bound_le_qy : 1 ≤ Y := by linarith
  have hS : S = h ^ 3 * T ^ 3 := by rw [hSd, mul_pow]
  have h_growth_conditions : Q ^ 11 * Y ≤ S / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num), hS, h_diff_at_4]
    have e0 : (10 : ℝ) ^ 9 ≤ Q ^ 2 := by linarith [mul_le_mul h_entropy_bound_6 h_entropy_bound_6 (by norm_num) h_log_height_nonneg_2.le]
    have e1 : Q ^ 11 * 10 ^ 9 ≤ T :=
      calc Q ^ 11 * 10 ^ 9 ≤ Q ^ 11 * Q ^ 2 := mul_le_mul_of_nonneg_left e0 (pow_pos h_log_height_nonneg_2 11).le
        _ = Q ^ 13 := by ring
        _ ≤ T := hQp 13 (by norm_num)
    have e2 : T ^ 4 ≤ h ^ 2 :=
      ((pow_le_pow_right₀ analytic_approx (by norm_num : 4 ≤ 10)).trans h_pow_le_h).trans
        (le_self_pow₀ norm_le_one_2 (by norm_num))
    calc Q ^ 11 * (h * T ^ 6) * 10 ^ 9 = (Q ^ 11 * 10 ^ 9) * (h * T ^ 6) := by ring
      _ ≤ T * (h * T ^ 6) := mul_le_mul_of_nonneg_right e1 (mul_pos height_bound_with_discriminant_height_and_lattice_definitions valuation_power_ratio_2).le
      _ = h * T ^ 3 * T ^ 4 := by ring
      _ ≤ h * T ^ 3 * h ^ 2 := mul_le_mul_of_nonneg_left e2 (mul_pos height_bound_with_discriminant_height_and_lattice_definitions (pow_pos valuation_subring_integral 3)).le
      _ = h ^ 3 * T ^ 3 := by ring
  have hTS : T ≤ S := by
    rw [hS]
    have implies_chain_step : T ≤ T ^ 3 := le_self_pow₀ analytic_approx (by norm_num)
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) norm_le_one_2) (pow_pos valuation_subring_integral 3).le]
  have h_t8_le_s : T ^ 8 ≤ S := by
    rw [hS]
    calc T ^ 8 ≤ T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
      _ ≤ h := h_pow_le_h
      _ ≤ h ^ 3 := le_self_pow₀ norm_le_one_2 (by norm_num)
      _ ≤ h ^ 3 * T ^ 3 := le_mul_of_one_le_right (pow_pos height_bound_with_discriminant_height_and_lattice_definitions 3).le (one_le_pow₀ analytic_approx)
  have h_t_sq_ge_9 : (10 : ℝ) ^ 9 ≤ T := by
    have := hQp 2 (by norm_num); linarith [mul_le_mul h_entropy_bound_6 h_entropy_bound_6 (by norm_num) h_log_height_nonneg_2.le]
  have s_pow_le_lambda : S ^ 140 ≤ Λ := by
    rw [hSd, ← pow_mul]; exact (pow_le_pow_right₀ one_le_ht (by omega)).trans hΛ
  refine ⟨Q, u, X, Y, ?_⟩
  unfold feasibility_conditions_feasible_parameter_existence
  exact ⟨hq_exists, hud, h_deriv_continuous, h_diff_at_4, hK, h_defect_lower_bound, valuation_subring_integral, analytic_approx, hr0, valuation_compat_3, mf_height_exponent_bound, h_entropy_bound_6, h_log_height_nonneg_2, h_q_plus_one_bound, h_theta_le_q_2, hQp,
    prime_le_pb, hQs, h_q_le_t, h_pow_le_h, height_bound_with_discriminant_height_and_lattice_definitions, norm_le_one_2, height_of_finite_family_nonneg, height_eq_one_when_in_ring, h_varpi_ne_zero, varpi_le_h, h_sc_bound_2, deficiency_eq_one, h_obtained_6, h_submodule_pow_le, h_inv_mul_2,
    hu0, q_rewrite, hu1, hu_basis, h_inv_pos_3, h_u_le_pow13, inv_u_le_one, htu, height_bounded_of_strict, h_pow_eq_4, q_pow_n_inv_le_one, log_t_ge_one, one_le_ht, h_u_exists, h_large_prime,
    h_log_s_nonneg, h_log_bound_19, ml_nonneg, mul_le_sq, hs0, pfaffian_as_determinant_of_submatrix, hs1, h_support_subset_7, hσ1, h_alg_indep_ext, threshold_x, is_homogeneous, h_log_nonneg_13, log_sigma_le, h_lam_nonneg,
    log_bound_44, norm_inv_two_real_le_one, entropy_subadditive_bound, h_sqrt_log_nonneg, h_x_times_varpi, rational_submodule_ext, c0_le_q, h_height_nonneg_3, sign_order_bound, h_div_le_q, h_sign_nonneg, h_tower, h_log_bound_75, log_bound_inequality,
    h_sign_order_bound, h_sum_pos, sqrt_ge_one, sqrt_le_self_3, h_cubic_identity_2, h_sqrt_bound_13, h_sqrt_bound_7, h_sqrt_r_sq, valuation_power_ratio_2, one_le_pow_t, log_height_nonneg, h_ht_le_y, t_pow_le_y, h_denom_bound_2,
    h_r_bound_le_qy, hS, h_growth_conditions, hTS, h_t8_le_s, h_t_sq_ge_9, s_pow_le_lambda⟩

end spectral_character_approximation.sieve_construction_estimates.multivariate_growth_bound.flow_structure
