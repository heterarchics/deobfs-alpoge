module
public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof
public import Proofs.asymptotic_estimate


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_parametric_existence_and_error_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.Filter spectral_character_approximation.cone_evaluation_bounds

open Classical

theorem arithmetic_inequality_for_parameters {C₀ A Θ t x o : ℝ} {r M c N : ℕ} (hC₀ : 1 ≤ C₀) (hΘ : 100 ≤ Θ) (h_third_3 : Θ ^ c ≤ t)
    (hxc : x ^ c ≤ t) (hr : (r : ℝ) ≤ x + 1) (h_o_nonneg : 0 ≤ o) (ho : o ≤ t ^ (-(6 / 10 : ℝ)))
    (hM : 1 ≤ (M : ℝ)) (h_c4_zero : 40 ≤ c) (hermitian_matrix_eq : 20 * A ≤ c) (hN : 200 * (4 * C₀ + 1) ≤ N) (pow_le_house_pow : 40 * N ≤ c) :
    C₀ * r ^ 2 * o + t ^ (-(9 / 10 : ℝ)) ≤ Θ ^ (-A) * Real.sqrt M / 200 := by
  have hc0 : 0 < c := by omega
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have height_eq_one_when_in_ring : 1 ≤ t := le_trans (one_le_pow₀ h_defect_lower_bound) h_third_3
  have height_of_finite_family_nonneg : 0 ≤ t := by linarith
  set b : ℝ := t ^ ((1 : ℝ) / 40) with hb
  have uniform_height_bound_for_large_k : ∀ k : ℕ, b ^ k = t ^ ((k : ℝ) / 40) := by
    intro k
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul height_of_finite_family_nonneg]
    congr 1
    ring
  have hb1 : 1 ≤ b := Real.one_le_rpow height_eq_one_when_in_ring (by norm_num)
  have corollary_Q : 0 < b := by linarith
  have product_valuation_bound_relation_valuation_construction : t = b ^ 40 := by rw [uniform_height_bound_for_large_k]; norm_num
  have h_b_le_n : 200 * (4 * C₀ + 1) ≤ b := by
    have h1 : ((100 : ℝ) ^ N) ^ 40 ≤ b ^ 40 := by
      rw [← product_valuation_bound_relation_valuation_construction, ← pow_mul]
      calc (100 : ℝ) ^ (N * 40) ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
        _ ≤ t := h_third_3
    have h2 : (100 : ℝ) ^ N ≤ b := le_of_pow_le_pow_left₀ (by norm_num) corollary_Q.le h1
    have h3 : (1 : ℝ) + N * 99 ≤ (1 + 99) ^ N := one_add_mul_le_pow (by norm_num) N
    norm_num at h3
    have h4 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hxb : x ≤ b := by
    by_contra hlt
    push_neg at hlt
    have h1 : b ^ c < x ^ c := pow_lt_pow_left₀ hlt corollary_Q.le (by omega)
    have h2 : b ^ 40 ≤ b ^ c := pow_le_pow_right₀ hb1 h_c4_zero
    linarith
  have norm_inv_two_real_le_one : (r : ℝ) ^ 2 ≤ 4 * b ^ 2 := by
    have h1 : (r : ℝ) ≤ 2 * b := by linarith
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have ho' : o ≤ (b ^ 24)⁻¹ := by
    rw [uniform_height_bound_for_large_k, ← Real.rpow_neg height_of_finite_family_nonneg]
    convert ho using 2
    norm_num
  have t_neg_pow_eq : t ^ (-(9 / 10 : ℝ)) = (b ^ 36)⁻¹ := by
    rw [uniform_height_bound_for_large_k, ← Real.rpow_neg height_of_finite_family_nonneg]
    norm_num
  have theta_pow_pos : (b ^ 2)⁻¹ ≤ Θ ^ (-A) := by
    rcases le_or_gt A 0 with hA | hA
    · have h1 : 1 ≤ Θ ^ (-A) := Real.one_le_rpow h_defect_lower_bound (by linarith)
      have h2 : (b ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb1)
      linarith
    · rw [Real.rpow_neg (by linarith)]
      apply inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
      have hcpos : (0 : ℝ) < c := by exact_mod_cast hc0
      calc Θ ^ A = (Θ ^ c) ^ (A / c) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            congr 1
            field_simp
        _ ≤ t ^ (A / c) := Real.rpow_le_rpow (by positivity) h_third_3 (by positivity)
        _ ≤ t ^ (((2 : ℕ) : ℝ) / 40) := by
            apply Real.rpow_le_rpow_of_exponent_le height_eq_one_when_in_ring
            rw [div_le_iff₀ hcpos]
            push_cast
            linarith
        _ = b ^ 2 := (uniform_height_bound_for_large_k 2).symm
  have b_mem_m : 1 ≤ Real.sqrt M := by
    have h1 := Real.sqrt_le_sqrt hM
    rwa [Real.sqrt_one] at h1
  set u : ℝ := b⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 corollary_Q
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hbu : b * u = 1 := mul_inv_cancel₀ corollary_Q.ne'
  have apply_hg_mem : (4 * C₀ + 1) * u ≤ 1 / 200 := by
    have h1 : 200 * (4 * C₀ + 1) * u ≤ b * u := mul_le_mul_of_nonneg_right h_b_le_n hu0.le
    rw [hbu] at h1
    linarith
  have h_pow_le_16 : (b ^ 24)⁻¹ = u ^ 24 := by rw [hu, inv_pow]
  have h_inv_pow_eq : (b ^ 36)⁻¹ = u ^ 36 := by rw [hu, inv_pow]
  have e2 : (b ^ 2)⁻¹ = u ^ 2 := by rw [hu, inv_pow]
  have block_two_two_one : b ^ 2 * u ^ 24 = u ^ 22 := by
    have h1 : b ^ 2 * u ^ 24 = (b * u) ^ 2 * u ^ 22 := by ring
    rw [h1, hbu]
    ring
  have blocks_eq : u ^ 22 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_radical_pos : u ^ 36 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have map_alg_ne_zero : 0 ≤ C₀ := by linarith
  have h_nonvanishing_3 : o ≤ u ^ 24 := h_pow_le_16 ▸ ho'
  have L1 : C₀ * r ^ 2 * o ≤ 4 * C₀ * u ^ 22 := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left norm_inv_two_real_le_one map_alg_ne_zero) h_nonvanishing_3 h_o_nonneg (by positivity)
    calc C₀ * r ^ 2 * o ≤ C₀ * (4 * b ^ 2) * u ^ 24 := h1
      _ = 4 * C₀ * (b ^ 2 * u ^ 24) := by ring
      _ = 4 * C₀ * u ^ 22 := by rw [block_two_two_one]
  have geometric_fiber_pullbacks : u ^ 2 / 200 ≤ Θ ^ (-A) * Real.sqrt M / 200 := by
    have h_cast_nonneg_4 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
    have h1 : u ^ 2 ≤ Θ ^ (-A) * Real.sqrt M := by
      rw [← e2]
      calc (b ^ 2)⁻¹ ≤ Θ ^ (-A) := theta_pow_pos
        _ = Θ ^ (-A) * 1 := (mul_one _).symm
        _ ≤ Θ ^ (-A) * Real.sqrt M := mul_le_mul_of_nonneg_left b_mem_m h_cast_nonneg_4
    linarith
  rw [t_neg_pow_eq, h_inv_pow_eq]
  have h3 : 4 * C₀ * u ^ 22 ≤ 4 * C₀ * u ^ 3 := mul_le_mul_of_nonneg_left blocks_eq (by linarith)
  have h4 : (4 * C₀ + 1) * u ^ 3 = u ^ 2 * ((4 * C₀ + 1) * u) := by ring
  have h5 : u ^ 2 * ((4 * C₀ + 1) * u) ≤ u ^ 2 * (1 / 200) := mul_le_mul_of_nonneg_left apply_hg_mem (by positivity)
  nlinarith

theorem main_existence_result_main_parametric_existence_and_error_bounds (hH : uniform_nonempty_property) (hT : spectral_character_approximation.pairing_pattern_structure.main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (sign_order_encard_bounds : ℕ) (D R o ε U δ : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → threshold_conditions c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → exponential_growth_condition η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ sign_order_encard_bounds →
    (sign_order_encard_bounds : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    zmod_equidistribution_main.sieve_condition sc →
    ∀ S : approximation_data_structure_sieve_construction_estimates w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.field_sieve_data sc Q₁ ((grid_function_type.exists_J_prime_halved (g a)).iterative_join h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ v : option_int_type, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (lift_box_element r S.st.y)))
        ((sign_order_encard_bounds : ℝ) / ((Real.toNNReal (2 / 5 * h)) : ℝ)) (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨C₀, c_ge_one, hC₀⟩ := spectral_character_approximation.sieve_construction_estimates.asymptotic_existence_and_bound_estimates.main_complexity_bound_main_existence_and_moment_bounds
  refine ⟨C₀, fun C hC A => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hC₀ C hC ce
  refine ⟨max (max c₁ 40) (max ⌈20 * A⌉₊ (40 * ⌈200 * (4 * C₀ + 1)⌉₊)), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ sign_order_encard_bounds D R o ε U δ hS hSt hr1 hrm hmn hD h_cc_nonzero eta_le_one hq' hlq hY h_transform_set c_in_r
    hε0 epsilon_minus_one_mem hD0 h_derivative_extension hR1 kernel_nonzero_2 h_o_nonneg ho hδ extension_defect threshold_bound_indexing_construction h_omega_tends_zero S Q₀ Q₁ _ _ h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy J R' choose_r_prime h_r_prime_ge_two v boolean_component_weight
  have valuation_subring_integral : 0 ≤ sc.T := le_trans (by positivity) h_omega_tends_zero.1
  have hU : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h7 := Real.rpow_nonneg valuation_subring_integral (1 / 1000 : ℝ)
    linarith
  have opaque_X_property_from_group_data := hc₁ c (by omega) Θ B x w sc h η m r σ₀ g q q' sign_order_encard_bounds D R o ε U δ hS hSt hr1 hrm hmn hD hq' hlq h_transform_set c_in_r
    hD0 h_derivative_extension hR1 kernel_nonzero_2 h_o_nonneg ho hδ hU S v
  have hh : 0 ≤ 2 / 5 * h := by
    have h7 : 0 ≤ sc.T ^ c := by positivity
    have z_sub_x_ne_zero := hS.t_pow_le_h
    linarith
  rw [Real.coe_toNNReal _ hh]
  have hx1 : 1 < ⌈x⌉₊ := by
    have h7 := hSt.h_threshold_8
    have z_sub_x_ne_zero := hS.n_le_two_en
    omega
  have hx : (1 : ℝ) < x := by exact_mod_cast Nat.lt_ceil.1 hx1
  have hr : (r : ℝ) ≤ x + 1 := by
    have h7 : (r : ℝ) ≤ m := by exact_mod_cast hrm
    have z_sub_x_ne_zero : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hS.n_le_two_en
    have h_sub_ne_zero := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    linarith
  have hM : 1 ≤ (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) := by
    haveI := kernel_nonzero_2
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (σ₀ × Fin (r + 1)))
  have hermitian_matrix_eq : 20 * A ≤ c := by
    have h7 := Nat.le_ceil (20 * A)
    have z_sub_x_ne_zero : (⌈20 * A⌉₊ : ℝ) ≤ c := by exact_mod_cast (by omega : ⌈20 * A⌉₊ ≤ c)
    linarith
  have h_sum_bound_3 := arithmetic_inequality_for_parameters (C₀ := C₀) (A := A) (N := ⌈200 * (4 * C₀ + 1)⌉₊) c_ge_one hSt.ge hSt.pow_le hS.sc_T_lower_bound hr
    h_o_nonneg ho hM (by omega) hermitian_matrix_eq (Nat.le_ceil _) (by omega)
  exact fun X hX => (opaque_X_property_from_group_data X hX).imp fun _ hu => ⟨hu.1, hu.2.trans h_sum_bound_3⟩

end spectral_character_approximation.sieve_construction_estimates.main_parametric_existence_and_error_bounds
