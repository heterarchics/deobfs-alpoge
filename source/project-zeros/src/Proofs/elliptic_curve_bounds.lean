module
public import Proofs.extension_data_structure
public import Proofs.projection_contraction_props
public import Proofs.independent_family_recursive_approx
public import Proofs.field_sieve_approximation_3
public import Proofs.galois_invariance_property

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.good_tower_construction.elliptic_curve_parameter_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem basic_open_set (E : main_structure_spectral_character_approximation L) :
    (100 : ℝ) ≤ E.Z ∧ (5 : ℝ) ≤ (E.P : ℝ) ∧ (E.P : ℝ) ≤ E.Z ∧ 1 ≤ Fintype.card E.w.D ∧
      (Fintype.card E.w.D : ℝ) ≤ E.Z ∧ E.w.supported_by_K_only ^ 4 ≤ E.Z := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have lam_pow_bound : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.lower_bound_on_M
  have moller_column_decomposition : 1 ≤ Fintype.card E.w.D := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.card_D_at_least_one E.w
  have h_card_le_bound_3 : (Fintype.card E.w.D : ℝ) ≤ E.w.supported_by_K_only := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.card_D_le_bound E.w
  have h_supported_by_k_2 : (1 : ℝ) ≤ E.w.supported_by_K_only := le_trans (by exact_mod_cast moller_column_decomposition) h_card_le_bound_3
  have h_support_bound_8 := E.bound_le_S
  refine ⟨one_point_weighted_sum_probabilistic_independence_bounds, lam_pow_bound, ?_, moller_column_decomposition, ?_, ?_⟩
  · exact le_trans (le_self_pow₀ (by linarith) (by omega)) E.pow_le
  · exact h_card_le_bound_3.trans (le_trans (le_self_pow₀ h_supported_by_k_2 (by norm_num)) h_support_bound_8)
  · exact le_trans (pow_le_pow_right₀ h_supported_by_k_2 (by norm_num)) h_support_bound_8

theorem beta_T_bounds (E : main_structure_spectral_character_approximation L) (hcR : 1 ≤ E.nat_matrix_to_real) :
    1 ≤ E.g.β ∧ E.sc.T ≤ E.g.β * E.sc.T ∧ E.g.β ≤ E.g.β * E.sc.T ∧ E.g.β * E.sc.T ≤ E.sc.lo ∧
      (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo ∧ E.g.β⁻¹ ≤ E.sc.τ ∧ E.sc.Y ≤ 2 * E.sc.lo := by
  obtain ⟨⟨⟨-, term_dkpmwk⟩, -, -, h_bound_122, h_beta_t_le_lo, -, -, -, of_target_result⟩, -⟩ := E.beta_T_bounds
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have one_le_exp_beta : 1 ≤ E.g.β := le_trans (one_le_pow₀ analytic_approx) h_bound_122
  have h_product_ge_one : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  refine ⟨one_le_exp_beta, le_mul_of_one_le_left (by linarith) one_le_exp_beta, le_mul_of_one_le_right (by linarith) analytic_approx,
    le_trans (le_self_pow₀ h_product_ge_one (by omega)) h_beta_t_le_lo, h_beta_t_le_lo, term_dkpmwk, of_target_result⟩

theorem upsilon_bounds (E : main_structure_spectral_character_approximation L) (hcR : 1 ≤ E.nat_matrix_to_real) :
    1 ≤ E.υ ∧ (E.υ : ℝ) ≤ E.Z / 5 + 1 ∧ E.sc.lo ≤ (E.P : ℝ) ^ E.υ ∧ 100 ≤ E.sc.lo := by
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, lam_pow_bound, -, -, -, -⟩ := basic_open_set E
  obtain ⟨-, pow_le_pow_scaled, -, h_ineq_4, -, -, -⟩ := beta_T_bounds E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have h_sc_lower_bound : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have h_sc_lo_ge_100 : 100 ≤ E.sc.lo := by linarith
  have lo_le_lo_sq : E.sc.lo ≤ E.sc.lo ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have h_sq_le_9 : E.sc.lo ^ 2 ≤ ((E.P : ℕ) : ℝ) ^ E.υ := E.sc_lo_sq_bound
  have key_witness_u : ((E.P : ℕ) : ℝ) ^ E.υ ≤ (E.P : ℕ) * E.sc.lo ^ 2 := E.h_pow_le_mul_lo_sq
  have h_one_le_upsilon : 1 ≤ E.υ := by
    rcases Nat.eq_zero_or_pos E.υ with h | h
    · exfalso
      rw [h, pow_zero] at h_sq_le_9
      nlinarith
    · exact h
  have h_log_e_ge_one : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have := Real.exp_one_lt_d9
    linarith
  have log_u_bound : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ Real.log (E.P : ℝ) + 2 * Real.sqrt E.Z := by
    have h1 : Real.log ((E.P : ℝ) ^ E.υ) ≤ Real.log ((E.P : ℝ) * E.sc.lo ^ 2) :=
      Real.log_le_log (pow_pos hP0 _) key_witness_u
    rw [Real.log_pow, Real.log_mul hP0.ne' (by positivity), Real.log_pow] at h1
    have := E.log_bound_sqrt
    push_cast at h1
    linarith
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ E.Z)
  have h_nonzero_action : 10 ≤ Real.sqrt E.Z := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt one_point_weighted_sum_probabilistic_independence_bounds
  refine ⟨h_one_le_upsilon, ?_, lo_le_lo_sq.trans h_sq_le_9, h_sc_lo_ge_100⟩
  have upsilon_minus_one_nonneg : (0 : ℝ) ≤ (E.υ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ E.υ := by exact_mod_cast h_one_le_upsilon
    linarith
  have h2 : ((E.υ : ℝ) - 1) * 1 ≤ ((E.υ : ℝ) - 1) * Real.log (E.P : ℝ) :=
    mul_le_mul_of_nonneg_left h_log_e_ge_one upsilon_minus_one_nonneg
  have h3 : 2 * Real.sqrt E.Z ≤ E.Z / 5 := by nlinarith
  nlinarith

theorem Y_sandwich_bound (E : main_structure_spectral_character_approximation L) (hcR : 1 ≤ E.nat_matrix_to_real) :
    E.sc.lo ≤ E.sc.Y ∧ E.sc.Y ≤ (E.P : ℝ) ^ (E.υ + 1) := by
  obtain ⟨-, lam_pow_bound, -, -, -, -⟩ := basic_open_set E
  obtain ⟨-, -, -, -, -, -, of_target_result⟩ := beta_T_bounds E hcR
  obtain ⟨-, -, h_exists_bounded, -⟩ := upsilon_bounds E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P', hP'⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.gaussian_sum_one_dim_bound
      rw [h, Finset.sum_empty] at this
      exact zero_ne_one this
    exact (E.sc.scaled_component_has P' hP').1.trans (E.sc.scaled_component_has P' hP').2
  · rw [pow_succ]
    have h2 : ((E.P : ℝ)) ^ E.υ * 2 ≤ (E.P : ℝ) ^ E.υ * (E.P : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_pos hP0 _).le
    linarith

theorem Z_bounded_by_P_to_nat_ceil (E : main_structure_spectral_character_approximation L) : E.Z ≤ (E.P : ℝ) ^ ⌈E.Z⌉₊ := by
  obtain ⟨-, lam_pow_bound, -, -, -, -⟩ := basic_open_set E
  have h1 : E.Z ≤ (⌈E.Z⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈E.Z⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈E.Z⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h1.trans (h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _))

theorem ceiling_bounds_for_m_r (E : main_structure_spectral_character_approximation L) (hcR : 1 ≤ E.nat_matrix_to_real) {m r : ℕ} (witt_map_eq : (m : ℝ) ≤ E.Z) (h_lin_indep_3 : (r : ℝ) ≤ E.Z ^ 3) :
    4 * E.υ * r + 2 * E.υ + (E.υ + 1) * m + ⌈E.Z ^ 2⌉₊ + 1 ≤ ⌈E.Z ^ 5⌉₊ ∧
      3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ ≤ ⌈E.Z ^ 2⌉₊ := by
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, -, -, -, -, -⟩ := basic_open_set E
  obtain ⟨-, upsilon_bound_2, -, -⟩ := upsilon_bounds E hcR
  have z5_le_ceil : E.Z ^ 5 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
  have lift_sequence_def : E.Z ^ 2 ≤ (⌈E.Z ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have h_ceil_lt_add_one : (⌈E.Z ^ 2⌉₊ : ℝ) < E.Z ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_ceil_lt_add : (⌈E.Z⌉₊ : ℝ) < E.Z + 1 := Nat.ceil_lt_add_one (by linarith)
  have zero_le_upsilon : (0 : ℝ) ≤ E.υ := by positivity
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h_mul_bound_4 : (E.υ : ℝ) * r ≤ (E.Z / 5 + 1) * E.Z ^ 3 := mul_le_mul upsilon_bound_2 h_lin_indep_3 hr0 (by positivity)
  have h_mul_bound_5 : ((E.υ : ℝ) + 1) * m ≤ (E.Z / 5 + 2) * E.Z := mul_le_mul (by linarith) witt_map_eq hm0 (by positivity)
  have h_last_result : (0 : ℝ) ≤ E.Z ^ 3 := by positivity
  have h_inj_2 : E.Z ^ 5 = E.Z ^ 3 * E.Z * E.Z := by ring
  have hZ2 : E.Z ^ 2 * 100 ≤ E.Z ^ 3 := by nlinarith
  have iterate_height_growth : E.Z ^ 3 * 100 ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_left one_point_weighted_sum_probabilistic_independence_bounds h_last_result
  have h_cubic_bound_10 : E.Z ^ 3 * E.Z * 100 ≤ E.Z ^ 3 * E.Z * E.Z :=
    mul_le_mul_of_nonneg_left one_point_weighted_sum_probabilistic_independence_bounds (by positivity)
  refine ⟨?_, ?_⟩
  · have : (4 * E.υ * r + 2 * E.υ + (E.υ + 1) * m + ⌈E.Z ^ 2⌉₊ + 1 : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := by
      nlinarith
    exact_mod_cast this
  · have : (3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ : ℝ) ≤ ⌈E.Z ^ 2⌉₊ := by
      nlinarith
    exact_mod_cast this

theorem log_q_card_bound (E : main_structure_spectral_character_approximation L) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ E.Z ^ 3 + 2) {k q : ℕ}
    (hk : (k : ℝ) ≤ 3 * E.Z ^ 5) (zero_character_bounded_denominator : 0 < q) (hq : (q : ℝ) ≤ (E.P : ℝ) ^ k) :
    a * (Fintype.card E.w.D : ℝ) * Real.log q ≤ E.Z ^ 12 := by
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, lam_pow_bound, h_poly_cond, -, h_d_exists, -⟩ := basic_open_set E
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast zero_character_bounded_denominator
  have h_log_inverse_eq : Real.log q ≤ k * Real.log (E.P : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hq
  have log_witness_bound : Real.log (E.P : ℝ) ≤ E.Z := (Real.log_le_sub_one_of_pos hP0).trans (by linarith)
  have h_log_nonneg_31 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by linarith)
  have h_log_le_q : 0 ≤ Real.log q := Real.log_nonneg integral_valued_implies_bounded_denominator
  have hk' : (k : ℝ) * Real.log (E.P : ℝ) ≤ 3 * E.Z ^ 5 * E.Z :=
    mul_le_mul hk log_witness_bound h_log_nonneg_31 (by positivity)
  have h_last_result : 2 ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans one_point_weighted_sum_probabilistic_independence_bounds (le_self_pow₀ (by linarith) (by norm_num)))
  calc a * (Fintype.card E.w.D : ℝ) * Real.log q ≤ (2 * E.Z ^ 3) * E.Z * (3 * E.Z ^ 5 * E.Z) := by
        gcongr
        · linarith
        · linarith
    _ = 6 * E.Z ^ 10 := by ring
    _ ≤ E.Z ^ 2 * E.Z ^ 10 := by gcongr; nlinarith
    _ = E.Z ^ 12 := by ring

theorem conductor_power_lower_bound (E : main_structure_spectral_character_approximation L) : 125 * E.Z ^ 4 ≤ (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) := by
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, lam_pow_bound, -, -, -, -⟩ := basic_open_set E
  have h1 := Z_bounded_by_P_to_nat_ceil E
  calc 125 * E.Z ^ 4 ≤ (E.P : ℝ) ^ 3 * ((E.P : ℝ) ^ ⌈E.Z⌉₊) ^ 4 := by
        gcongr
        · calc (125 : ℝ) = 5 ^ 3 := by norm_num
            _ ≤ (E.P : ℝ) ^ 3 := by gcongr
    _ = (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) := by ring

theorem tau_bound_with_Q (E : main_structure_spectral_character_approximation L) (hcR : 1 ≤ E.nat_matrix_to_real) {m r : ℕ} (witt_map_eq : (m : ℝ) ≤ E.Z)
    (h_lin_indep_3 : (r : ℝ) ≤ E.Z ^ 3) {Q : ℝ} (hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ Q) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ E.sc.Y) :
    4 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * x ^ m / Q ≤ E.sc.τ / 8 := by
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, lam_pow_bound, -, -, h_d_exists, -⟩ := basic_open_set E
  obtain ⟨one_le_exp_beta, pow_le_pow_scaled, h_beta_bound_3, h_ineq_4, -, term_dkpmwk, -⟩ := beta_T_bounds E hcR
  obtain ⟨-, -, h_exists_bounded, -⟩ := upsilon_bounds E hcR
  obtain ⟨-, hY⟩ := Y_sandwich_bound E hcR
  obtain ⟨-, hN2⟩ := ceiling_bounds_for_m_r E hcR witt_map_eq h_lin_indep_3
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have h_log_height_nonneg_2 : 0 < Q := lt_of_lt_of_le (pow_pos hP0 _) hQ
  have beta_ne_zero : 0 < E.g.β := by linarith
  have hA : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) ≤ 125 * E.Z ^ 4 := by
    have h1 : ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ (2 * E.Z ^ 3) * E.Z := by
      have h_last_result : 1 ≤ E.Z ^ 3 := by nlinarith
      gcongr
      linarith
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 4]
  have hxm : x ^ m ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hx0 (hx.trans hY) m
  have h_prime_factor : E.g.β ≤ (E.P : ℝ) ^ E.υ := h_beta_bound_3.trans (h_ineq_4.trans h_exists_bounded)
  have key : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m * E.g.β ≤ Q := by
    calc 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m * E.g.β
        ≤ (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) * (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
          gcongr
          exact hA.trans (conductor_power_lower_bound E)
      _ = (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ) := by ring
      _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ := pow_le_pow_right₀ hP1 hN2
      _ ≤ Q := hQ
  rw [div_le_iff₀ h_log_height_nonneg_2]
  have h2 : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m ≤ E.g.β⁻¹ * Q := by
    rw [le_inv_mul_iff₀ beta_ne_zero]
    linarith
  have h3 : E.g.β⁻¹ * Q ≤ E.sc.τ * Q := mul_le_mul_of_nonneg_right term_dkpmwk h_log_height_nonneg_2.le
  nlinarith

theorem beta_T_power_bound (E : main_structure_spectral_character_approximation L) (hcR : 1 ≤ E.nat_matrix_to_real) {c m r : ℕ} (hc : c ≤ E.nat_matrix_to_real) (witt_map_eq : (m : ℝ) ≤ E.Z)
    (h_lin_indep_3 : (r : ℝ) ≤ E.Z ^ 3) {Q : ℝ} (hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ Q) :
    E.sc.Y ^ m * (E.g.β * E.sc.T) ^ c ≤ Q := by
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, lam_pow_bound, -, -, -, -⟩ := basic_open_set E
  obtain ⟨one_le_exp_beta, -, -, -, h_beta_t_le_lo, -, -⟩ := beta_T_bounds E hcR
  obtain ⟨-, -, h_exists_bounded, h_sc_lo_ge_100⟩ := upsilon_bounds E hcR
  obtain ⟨h_lo_bounded, hY⟩ := Y_sandwich_bound E hcR
  obtain ⟨-, hN2⟩ := ceiling_bounds_for_m_r E hcR witt_map_eq h_lin_indep_3
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have h_product_ge_one : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  calc E.sc.Y ^ m * (E.g.β * E.sc.T) ^ c ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
        gcongr
        · rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hY m
        · exact (pow_le_pow_right₀ h_product_ge_one hc).trans (h_beta_t_le_lo.trans h_exists_bounded)
    _ = (E.P : ℝ) ^ ((E.υ + 1) * m + E.υ) := by ring
    _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ := pow_le_pow_right₀ hP1 (by omega)
    _ ≤ Q := hQ

theorem triple_bound_with_T (E : main_structure_spectral_character_approximation L) (hcR : 1 ≤ E.nat_matrix_to_real) {c r : ℕ} (hc : c ≤ E.nat_matrix_to_real) (h_lin_indep_3 : (r : ℝ) ≤ E.Z ^ 3)
    (hT : E.Z ^ 12 ≤ E.sc.T) :
    E.sc.T ^ c ≤ (E.P : ℝ) ^ E.υ ∧
      8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) / (E.P : ℝ) ^ E.υ ≤ E.sc.τ ∧
      E.w.supported_by_K_only ^ 4 * (E.P : ℝ) ≤ (E.P : ℝ) ^ E.υ := by
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, lam_pow_bound, h_poly_cond, -, h_d_exists, open_set_result⟩ := basic_open_set E
  obtain ⟨one_le_exp_beta, pow_le_pow_scaled, h_beta_bound_3, h_ineq_4, h_beta_t_le_lo, term_dkpmwk, -⟩ := beta_T_bounds E hcR
  obtain ⟨-, -, h_exists_bounded, h_sc_lo_ge_100⟩ := upsilon_bounds E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have h_product_ge_one : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have h_sq_le_9 : E.sc.lo ^ 2 ≤ ((E.P : ℕ) : ℝ) ^ E.υ := E.sc_lo_sq_bound
  have hZ2 : E.Z * E.Z ≤ E.Z ^ 12 := by
    rw [← pow_two]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · calc E.sc.T ^ c ≤ (E.g.β * E.sc.T) ^ c := by gcongr
      _ ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real := pow_le_pow_right₀ h_product_ge_one hc
      _ ≤ (E.P : ℝ) ^ E.υ := h_beta_t_le_lo.trans h_exists_bounded
  · have hu0 : 0 < (E.P : ℝ) ^ E.υ := pow_pos hP0 _
    have beta_ne_zero : 0 < E.g.β := by linarith
    have hA : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
      have h_last_result : 1 ≤ E.Z ^ 3 := by nlinarith
      have h1 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ 8 * (2 * E.Z ^ 3) * E.Z := by
        gcongr
        linarith
      have h2 : 8 * (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 12 := by
        have : E.Z ^ 12 = E.Z ^ 4 * E.Z ^ 8 := by ring
        have z_sub_x_ne_zero : 16 ≤ E.Z ^ 8 := by nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ E.Z) (by norm_num : 1 ≤ 8)]
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 4]
      linarith
    rw [div_le_iff₀ hu0]
    have h1 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * E.g.β ≤ (E.P : ℝ) ^ E.υ := by
      calc 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * E.g.β ≤ (E.g.β * E.sc.T) * (E.g.β * E.sc.T) := by
            nlinarith
        _ = (E.g.β * E.sc.T) ^ 2 := by ring
        _ ≤ E.sc.lo ^ 2 := by gcongr
        _ ≤ _ := h_sq_le_9
    have h2 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.g.β⁻¹ * (E.P : ℝ) ^ E.υ := by
      rw [le_inv_mul_iff₀ beta_ne_zero]; linarith
    have h3 : E.g.β⁻¹ * (E.P : ℝ) ^ E.υ ≤ E.sc.τ * (E.P : ℝ) ^ E.υ := mul_le_mul_of_nonneg_right term_dkpmwk hu0.le
    linarith
  · have h1 : E.w.supported_by_K_only ^ 4 * (E.P : ℝ) ≤ E.Z * E.Z := mul_le_mul open_set_result h_poly_cond hP0.le (by linarith)
    linarith

end spectral_character_approximation.good_tower_construction.elliptic_curve_parameter_bounds

end
