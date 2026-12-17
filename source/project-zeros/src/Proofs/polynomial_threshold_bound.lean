module

public import Proofs.parameter_construction_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.independent_set_frobenius_density

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_threshold_with_polynomial_bounds (a : ℝ) (ha : 0 ≤ a) (cH d scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c' nat_matrix_to_real threshold_n : ℕ) (uniform_exponent : ℝ) (h_uniform_exponent : 1 ≤ uniform_exponent) (h_case : 2 ≤ scalar_multiple_of_set_sequence)
    (intro_hypothesis : threshold_n ≤ scalar_multiple_of_set_sequence) (hcR : nat_matrix_to_real = threshold_n + 8) (h_transform_set : nat_matrix_to_real ≤ c') (height_product_bound : 5 * scalar_multiple_of_set_sequence * uniform_exponent + 1 ≤ cubic_degree_bound_bounded_height_framework) :
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ (x T h lo Y Λ supported_by_K_only Z : ℝ), x₀ ≤ x → x ^ c ≤ T →
      T ^ c ≤ h → (h * T) ^ c ≤ lo → (h * T) ^ c ≤ Λ → lo ≤ Y → Real.log Y ≤ B * Real.log x → x ≤ Z →
      Z ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) → 10 * uniform_exponent * max supported_by_K_only 1 ≤ Z →
      Z ^ (10 * (scalar_multiple_of_set_sequence + cubic_degree_bound_bounded_height_framework) + 100) ≤ h ∧ (Z ^ scalar_multiple_of_set_sequence) ^ 20 ≤ T ∧ (Z ^ scalar_multiple_of_set_sequence) ^ c' ≤ T ∧ (x ^ (a + 12)) ^ (cH + 1) ≤ T ∧
      (T ^ c)⁻¹ ≤ ((Z ^ scalar_multiple_of_set_sequence) ^ (nat_matrix_to_real + 2))⁻¹ ∧ (T ^ c)⁻¹ ≤ ((Z ^ scalar_multiple_of_set_sequence) ^ nat_matrix_to_real)⁻¹ ∧ (T ^ c)⁻¹ ≤ (T ^ c')⁻¹ ∧
      (⌈Z⌉₊ : ℝ) * Real.log Y ≤ Z ^ scalar_multiple_of_set_sequence ∧ 1 ≤ h * x * Z ^ scalar_multiple_of_set_sequence ∧ (h * x * Z ^ scalar_multiple_of_set_sequence) ^ c' ≤ lo ∧
      (h * x * Z ^ scalar_multiple_of_set_sequence * Z ^ scalar_multiple_of_set_sequence) ^ c' ≤ Λ ∧ h * x * (Z ^ scalar_multiple_of_set_sequence) ^ (c' + 1) ≤ Real.exp ((Z ^ scalar_multiple_of_set_sequence) ^ 5) ∧
      (c' : ℝ) ≤ Z ^ scalar_multiple_of_set_sequence ∧ Z ^ 2 * Real.exp (((Z ^ scalar_multiple_of_set_sequence) ^ 5) ^ uniform_exponent * uniform_exponent) ≤ Real.exp (Z ^ cubic_degree_bound_bounded_height_framework) ∧
      uniform_exponent * max supported_by_K_only 1 * (Z ^ scalar_multiple_of_set_sequence) ^ 2 * (10 * (((Z ^ scalar_multiple_of_set_sequence) ^ nat_matrix_to_real)⁻¹ * (Z ^ scalar_multiple_of_set_sequence) ^ 2)) ≤ ((Z ^ scalar_multiple_of_set_sequence) ^ threshold_n)⁻¹ ∧
      ∀ β₁ : ℝ, h * x / (Real.exp 1 * Z) ≤ β₁ → β₁ ≤ h * x →
        (Z ^ scalar_multiple_of_set_sequence) ^ c' ≤ β₁ ∧ (Z ^ scalar_multiple_of_set_sequence) ^ nat_matrix_to_real ≤ β₁ ∧ (β₁ * Z ^ scalar_multiple_of_set_sequence) ^ nat_matrix_to_real ≤ lo ∧ (β₁ * Z ^ scalar_multiple_of_set_sequence) ^ nat_matrix_to_real ≤ Λ ∧
          1 ≤ β₁ * Z ∧ β₁ * Z ≤ Real.exp ((Z ^ scalar_multiple_of_set_sequence) ^ 5) := by
  subst hcR
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31)) ≤ K :=
    ⟨_, Nat.le_ceil _⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (a + 12) * ((cH + 1 : ℕ) : ℝ) ≤ A := ⟨_, Nat.le_ceil _⟩
  refine ⟨K * (10 * (scalar_multiple_of_set_sequence + cubic_degree_bound_bounded_height_framework) + 100 + scalar_multiple_of_set_sequence * (c' + 2) + 20 * scalar_multiple_of_set_sequence + 2) + A + c' + 1,
    fun c hc B => ?_⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = 2 * (|B| + 1 + (K : ℝ) * scalar_multiple_of_set_sequence * (c' + 1)) := ⟨_, rfl⟩
  refine ⟨max 10 (max (c' : ℝ) (4 * B' ^ 2)), ?_⟩
  intro x T h lo Y Λ supported_by_K_only Z hx h_prod_ne_zero h_intro_var_12 hlo hΛ h_lo_bounded hY h_is_integral_14 h_pow_le_e h_z_in_l
  have height_bounds_5 : 10 ≤ x := le_trans (le_max_left _ _) hx
  have h_bounded_dependence_5 : (c' : ℝ) ≤ x := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hx
  have hxB : 4 * B' ^ 2 ≤ x := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have z_lower_bound : 10 ≤ Z := by linarith
  have jac_det_field : 1 ≤ Z := by linarith
  have h_z_nonneg : 0 < Z := by linarith
  have hZne : Z ≠ 0 := h_z_nonneg.ne'
  have h_ceil_pos_2 : scalar_multiple_of_set_sequence ≠ 0 := by omega
  have proper_subgroup_bound : Z ≤ x ^ K := by
    calc Z ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) := h_pow_le_e
      _ ≤ x ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hK
      _ = x ^ K := Real.rpow_natCast x K
  have h_bound_92 : c' ≤ c := by omega
  have analytic_approx : 1 ≤ T := le_trans (one_le_pow₀ hx1) h_prod_ne_zero
  have valuation_subring_integral : 0 < T := by linarith
  have h_torsion_transfer : ∀ m : ℕ, m ≤ c → x ^ m ≤ T := fun m hm =>
    le_trans (pow_le_pow_right₀ hx1 hm) h_prod_ne_zero
  have hZT : ∀ n : ℕ, n ≤ 10 * (scalar_multiple_of_set_sequence + cubic_degree_bound_bounded_height_framework) + 100 + scalar_multiple_of_set_sequence * (c' + 2) + 20 * scalar_multiple_of_set_sequence + 2 →
      Z ^ n ≤ T := by
    intro n hn
    calc Z ^ n ≤ (x ^ K) ^ n := pow_le_pow_left₀ h_z_nonneg.le proper_subgroup_bound n
      _ = x ^ (K * n) := (pow_mul x K n).symm
      _ ≤ T := h_torsion_transfer _ (le_trans (Nat.mul_le_mul_left K hn) (by omega))
  have h_t_le_t_pow_c : T ≤ T ^ c := le_self_pow₀ analytic_approx (by omega)
  have h_exact_normal : T ≤ h := le_trans h_t_le_t_pow_c h_intro_var_12
  have norm_le_one_2 : 1 ≤ h := le_trans analytic_approx h_exact_normal
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have one_le_ht : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have h_obtain_4 : ∀ m : ℕ, m ≤ c → (h * T) ^ m ≤ lo := fun m hm =>
    le_trans (pow_le_pow_right₀ one_le_ht hm) hlo
  have ht_pow_le_lambda : ∀ m : ℕ, m ≤ c → (h * T) ^ m ≤ Λ := fun m hm =>
    le_trans (pow_le_pow_right₀ one_le_ht hm) hΛ
  have h_denom_bound_2 : h ≤ Y := by
    have h1 : h ≤ h * T := le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions.le analytic_approx
    have h2 := h_obtain_4 1 (by omega)
    rw [pow_one] at h2
    linarith
  have h_r_bound_le_qy : 1 ≤ Y := by linarith
  have log_height_nonneg : 0 < Y := by linarith
  have h_height_bound_23 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_log_pos_3 : 0 ≤ Real.log Y := Real.log_nonneg h_r_bound_le_qy
  have hKc : (0 : ℝ) ≤ (K : ℝ) * scalar_multiple_of_set_sequence * (c' + 1) := by positivity
  have b_nonneg : 0 ≤ B' := by rw [hB']; positivity
  have v_le_bound_expr : B' * Real.log x ≤ x := by
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have h_log_card_bound_5 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    have h_log_two_nonneg : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    have hsB : 2 * B' ≤ Real.sqrt x :=
      (Real.le_sqrt (by positivity) hx0.le).mpr (by linarith [show (2 * B') ^ 2 = 4 * B' ^ 2 by ring])
    have hl : Real.log x ≤ 2 * Real.sqrt x := by linarith
    calc B' * Real.log x ≤ B' * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hl b_nonneg
      _ = (2 * B') * Real.sqrt x := by ring
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right hsB hs0
      _ = x := hss
  have h_log_bound_166 : Real.log Z ≤ K * Real.log x := by
    calc Real.log Z ≤ Real.log (x ^ K) := Real.log_le_log h_z_nonneg proper_subgroup_bound
      _ = K * Real.log x := by rw [Real.log_pow]
  have h_log_y_eq : Real.log Y ≤ |B| * Real.log x :=
    le_trans hY (mul_le_mul_of_nonneg_right (le_abs_self B) h_height_bound_23)
  have h_ratio_eq_lam : Real.log h ≤ Real.log Y := Real.log_le_log height_bound_with_discriminant_height_and_lattice_definitions h_denom_bound_2
  have hZW : Z ≤ Z ^ scalar_multiple_of_set_sequence := le_self_pow₀ jac_det_field h_ceil_pos_2
  have implies_sum_bounds : 1 ≤ Z ^ scalar_multiple_of_set_sequence := le_trans jac_det_field hZW
  have h_w_nonneg_2 : 0 < Z ^ scalar_multiple_of_set_sequence := by linarith
  have hxW : x * Z ^ scalar_multiple_of_set_sequence ≤ T := by
    calc x * Z ^ scalar_multiple_of_set_sequence ≤ Z * Z ^ scalar_multiple_of_set_sequence := mul_le_mul_of_nonneg_right h_is_integral_14 h_w_nonneg_2.le
      _ = Z ^ (scalar_multiple_of_set_sequence + 1) := (pow_succ' Z scalar_multiple_of_set_sequence).symm
      _ ≤ T := hZT _ (by omega)
  have power_le_t : x * Z ^ scalar_multiple_of_set_sequence * Z ^ scalar_multiple_of_set_sequence ≤ T := by
    calc x * Z ^ scalar_multiple_of_set_sequence * Z ^ scalar_multiple_of_set_sequence ≤ Z * Z ^ scalar_multiple_of_set_sequence * Z ^ scalar_multiple_of_set_sequence := by gcongr
      _ = Z ^ (2 * scalar_multiple_of_set_sequence + 1) := by rw [pow_succ', two_mul, pow_add];       ring
      _ ≤ T := hZT _ (by omega)
  have hP : h * x * (Z ^ scalar_multiple_of_set_sequence) ^ (c' + 1) ≤ Real.exp ((Z ^ scalar_multiple_of_set_sequence) ^ 5) := by
    have hP0 : 0 < h * x * (Z ^ scalar_multiple_of_set_sequence) ^ (c' + 1) := by positivity
    rw [← Real.exp_log hP0, Real.exp_le_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h_inj_2 : Z ≤ (Z ^ scalar_multiple_of_set_sequence) ^ 5 := by
      rw [← pow_mul]; exact le_self_pow₀ jac_det_field (Nat.mul_ne_zero h_ceil_pos_2 (by norm_num))
    have h_intro_13 : ((c' + 1 : ℕ) : ℝ) * ((scalar_multiple_of_set_sequence : ℝ) * Real.log Z) ≤
        (K : ℝ) * scalar_multiple_of_set_sequence * (c' + 1) * Real.log x := by
      push_cast
      calc ((c' : ℝ) + 1) * ((scalar_multiple_of_set_sequence : ℝ) * Real.log Z) = (((c' : ℝ) + 1) * scalar_multiple_of_set_sequence) * Real.log Z := by
            ring
        _ ≤ (((c' : ℝ) + 1) * scalar_multiple_of_set_sequence) * (K * Real.log x) :=
            mul_le_mul_of_nonneg_left h_log_bound_166 (by positivity)
        _ = (K : ℝ) * scalar_multiple_of_set_sequence * (c' + 1) * Real.log x := by ring
    have hS : (|B| + 1 + (K : ℝ) * scalar_multiple_of_set_sequence * (c' + 1)) * Real.log x ≤ B' * Real.log x :=
      mul_le_mul_of_nonneg_right (by rw [hB']; linarith [abs_nonneg B]) h_height_bound_23
    push_cast at h_intro_13 ⊢
    linarith [h_ratio_eq_lam, h_log_y_eq, h_intro_13, hS, v_le_bound_expr, h_is_integral_14, h_inj_2]
  have hceil : (⌈Z⌉₊ : ℝ) ≤ Z + 1 := (Nat.ceil_lt_add_one h_z_nonneg.le).le
  have h_log_bound_70 : Real.log Y ≤ Z / 2 := by
    have : |B| * Real.log x ≤ B' / 2 * Real.log x :=
      mul_le_mul_of_nonneg_right (by rw [hB']; linarith) h_height_bound_23
    linarith [h_log_y_eq, v_le_bound_expr, h_is_integral_14]
  have z_pow_le_z_ck : Z ^ 2 ≤ Z ^ scalar_multiple_of_set_sequence := pow_le_pow_right₀ jac_det_field h_case
  have hV : ((Z ^ scalar_multiple_of_set_sequence) ^ 5) ^ uniform_exponent = Z ^ ((scalar_multiple_of_set_sequence : ℝ) * 5 * uniform_exponent) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul h_z_nonneg.le]
    congr 1
    push_cast
    ring
  have h_ceil_le_two_t : (2 : ℝ) ≤ scalar_multiple_of_set_sequence := by exact_mod_cast h_case
  have z_pow_ineq : Z ^ 2 ≤ ((Z ^ scalar_multiple_of_set_sequence) ^ 5) ^ uniform_exponent := by
    rw [hV, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le jac_det_field
    push_cast
    linarith [mul_le_mul h_ceil_le_two_t h_uniform_exponent zero_le_one (by positivity : (0 : ℝ) ≤ scalar_multiple_of_set_sequence)]
  have z_power_inequality : Z * ((Z ^ scalar_multiple_of_set_sequence) ^ 5) ^ uniform_exponent ≤ Z ^ cubic_degree_bound_bounded_height_framework := by
    rw [hV, ← Real.rpow_natCast Z cubic_degree_bound_bounded_height_framework]
    calc Z * Z ^ ((scalar_multiple_of_set_sequence : ℝ) * 5 * uniform_exponent) = Z ^ ((scalar_multiple_of_set_sequence : ℝ) * 5 * uniform_exponent + 1) := by
          rw [Real.rpow_add_one hZne]; ring
      _ ≤ Z ^ (cubic_degree_bound_bounded_height_framework : ℝ) := Real.rpow_le_rpow_of_exponent_le jac_det_field (by linarith)
  have obtain_rest : 10 * uniform_exponent ≤ Z := le_trans (le_mul_of_one_le_right (by positivity)
    (le_max_right _ _)) h_z_in_l
  have hcM : 10 * uniform_exponent * max supported_by_K_only 1 ≤ (Z ^ scalar_multiple_of_set_sequence) ^ 4 :=
    le_trans h_z_in_l (le_trans hZW (le_self_pow₀ implies_sum_bounds (by norm_num)))
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have e_z_nonneg : 0 < Real.exp 1 * Z := by positivity
  have beta_one_bound : ∀ β₁ : ℝ, h * x / (Real.exp 1 * Z) ≤ β₁ → (Z ^ scalar_multiple_of_set_sequence) ^ c' ≤ β₁ := by
    intro β₁ one_le_exp_beta
    refine le_trans ?_ one_le_exp_beta
    rw [le_div_iff₀ e_z_nonneg]
    calc (Z ^ scalar_multiple_of_set_sequence) ^ c' * (Real.exp 1 * Z) ≤ (Z ^ scalar_multiple_of_set_sequence) ^ c' * (Z * Z) := by
          gcongr; linarith
      _ = Z ^ (scalar_multiple_of_set_sequence * c' + 2) := by rw [← pow_mul, pow_add, sq]
      _ ≤ T := hZT _ (by have := Nat.mul_le_mul_left scalar_multiple_of_set_sequence (Nat.le_add_right c' 2); omega)
      _ ≤ h := h_exact_normal
      _ ≤ h * x := le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions.le hx1
  refine ⟨(hZT _ (by omega)).trans h_exact_normal, by rw [← pow_mul]; exact hZT _ (by omega),
    by rw [← pow_mul]; exact hZT _ (by have := Nat.mul_le_mul_left scalar_multiple_of_set_sequence (Nat.le_add_right c' 2); omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP, ?_, ?_,
    ?_, fun β₁ one_le_exp_beta h_norm_sq => ?_⟩
  · calc (x ^ (a + 12)) ^ (cH + 1) = x ^ ((a + 12) * ((cH + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      _ ≤ x ^ (A : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hA
      _ = x ^ A := Real.rpow_natCast x A
      _ ≤ T := h_torsion_transfer _ (by omega)
  · exact inv_anti₀ (by positivity) (by
      rw [← pow_mul]; exact (hZT _ (by have := Nat.mul_le_mul_left scalar_multiple_of_set_sequence (show threshold_n + 8 + 2 ≤ c' + 2 by omega); omega)).trans h_t_le_t_pow_c)
  · exact inv_anti₀ (by positivity) (by
      rw [← pow_mul]; exact (hZT _ (by have := Nat.mul_le_mul_left scalar_multiple_of_set_sequence (show threshold_n + 8 ≤ c' + 2 by omega); omega)).trans h_t_le_t_pow_c)
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx h_bound_92)
  · calc (⌈Z⌉₊ : ℝ) * Real.log Y ≤ (Z + 1) * (Z / 2) :=
          mul_le_mul hceil h_log_bound_70 h_log_pos_3 (by linarith)
      _ ≤ Z ^ 2 := by linarith [mul_nonneg h_z_nonneg.le (sub_nonneg.mpr jac_det_field)]
      _ ≤ Z ^ scalar_multiple_of_set_sequence := z_pow_le_z_ck
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le norm_le_one_2 hx1) implies_sum_bounds
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ c') (h_obtain_4 c' h_bound_92)
    calc h * x * Z ^ scalar_multiple_of_set_sequence = h * (x * Z ^ scalar_multiple_of_set_sequence) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left hxW height_bound_with_discriminant_height_and_lattice_definitions.le
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ c') (ht_pow_le_lambda c' h_bound_92)
    calc h * x * Z ^ scalar_multiple_of_set_sequence * Z ^ scalar_multiple_of_set_sequence = h * (x * Z ^ scalar_multiple_of_set_sequence * Z ^ scalar_multiple_of_set_sequence) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left power_le_t height_bound_with_discriminant_height_and_lattice_definitions.le
  · linarith
  · calc Z ^ 2 * Real.exp (((Z ^ scalar_multiple_of_set_sequence) ^ 5) ^ uniform_exponent * uniform_exponent)
        ≤ Real.exp (Z ^ 2) * Real.exp (((Z ^ scalar_multiple_of_set_sequence) ^ 5) ^ uniform_exponent * uniform_exponent) := by
          gcongr; linarith [Real.add_one_le_exp (Z ^ 2)]
      _ = Real.exp (Z ^ 2 + ((Z ^ scalar_multiple_of_set_sequence) ^ 5) ^ uniform_exponent * uniform_exponent) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Z ^ cubic_degree_bound_bounded_height_framework) := by
          rw [Real.exp_le_exp]
          have hV0 : 0 ≤ ((Z ^ scalar_multiple_of_set_sequence) ^ 5) ^ uniform_exponent := by positivity
          linarith [mul_nonneg (show 0 ≤ Z - uniform_exponent - 1 by linarith) hV0, z_power_inequality, z_pow_ineq]
  · have hp0 : 0 < (Z ^ scalar_multiple_of_set_sequence) ^ threshold_n := by positivity
    have h_lift_decomposition : 0 < (Z ^ scalar_multiple_of_set_sequence) ^ 4 := by positivity
    calc uniform_exponent * max supported_by_K_only 1 * (Z ^ scalar_multiple_of_set_sequence) ^ 2 * (10 * (((Z ^ scalar_multiple_of_set_sequence) ^ (threshold_n + 8))⁻¹ * (Z ^ scalar_multiple_of_set_sequence) ^ 2))
        = (10 * uniform_exponent * max supported_by_K_only 1) / (Z ^ scalar_multiple_of_set_sequence) ^ 4 * ((Z ^ scalar_multiple_of_set_sequence) ^ threshold_n)⁻¹ := by
          rw [pow_add]; field_simp
      _ ≤ 1 * ((Z ^ scalar_multiple_of_set_sequence) ^ threshold_n)⁻¹ := by
          gcongr; exact (div_le_one h_lift_decomposition).mpr  hcM
      _ = ((Z ^ scalar_multiple_of_set_sequence) ^ threshold_n)⁻¹ := one_mul _
  · have beta_ne_zero : 0 < h * x / (Real.exp 1 * Z) := by positivity
    have prime_factor_result : 0 < β₁ := lt_of_lt_of_le beta_ne_zero one_le_exp_beta
    have h_beta_mem : β₁ * Z ^ scalar_multiple_of_set_sequence ≤ h * T := by
      calc β₁ * Z ^ scalar_multiple_of_set_sequence ≤ h * x * Z ^ scalar_multiple_of_set_sequence := by gcongr
        _ = h * (x * Z ^ scalar_multiple_of_set_sequence) := by ring
        _ ≤ h * T := mul_le_mul_of_nonneg_left           hxW     height_bound_with_discriminant_height_and_lattice_definitions.le
    refine ⟨beta_one_bound β₁ one_le_exp_beta, le_trans (pow_le_pow_right₀ implies_sum_bounds h_transform_set) (beta_one_bound β₁ one_le_exp_beta),
      le_trans (pow_le_pow_left₀ (by positivity) h_beta_mem _) (h_obtain_4 _ (by omega)),
      le_trans (pow_le_pow_left₀ (by positivity) h_beta_mem _) (ht_pow_le_lambda _ (by omega)), ?_, ?_⟩
    · have hxh : x ≤ h * x := le_mul_of_one_le_left    hx0.le norm_le_one_2
      have h1 : 1 ≤ h * x / Real.exp 1 := (one_le_div  he0).mpr (by linarith)
      calc (1 : ℝ) ≤ h * x / Real.exp 1 := h1
        _ = h * x / (Real.exp 1 * Z) * Z := by
            rw [div_mul_eq_mul_div, mul_div_mul_right  _ _ hZne]
        _ ≤ β₁ * Z := by gcongr
    · calc β₁ * Z ≤ h * x * Z := by gcongr
        _ ≤ h * x * (Z ^ scalar_multiple_of_set_sequence) ^ (c' + 1) := by
            gcongr
            rw [← pow_mul]
            exact le_self_pow₀ jac_det_field (Nat.mul_ne_zero h_ceil_pos_2 (by omega))
        _ ≤ _ := hP

end spectral_character_approximation.independent_set_frobenius_density
