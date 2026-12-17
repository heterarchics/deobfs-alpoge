module
public import Proofs.field_approximation_condition
public import Proofs.unbounded_heights_field
public import Proofs.sieve_density_frobenius
public import Proofs.exponential_approximation_existence
public import Proofs.prime_product_approximation
public import Proofs.power_bound_inequalities
public import Proofs.diophantine_approx_existence_2
public import Proofs.galois_field_asymptotic
public import Proofs.projection_module_properties
public import Proofs.log_pow_linear_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure field_construction_data_field_galois_approximation_2 (w : main_construction_data_additive_combinatorics_sieve L) (c c' c_i_in_E cH m : ℕ) (q₀ : Nat.Primes) where
  sc : sieve_parameter_context
  sc₁ : sieve_parameter_context
  g : Parameters
  Lp : ℕ
  ℓ : ℝ
  T' : ℝ
  Qs : Finset Nat.Primes
  N₀ : ℕ
  e : ℕ → ℕ
  v₁ : ℕ
  rho_image_in_adjoin : ℕ → ℕ
  rho_image_in_ball : ℕ
  n_eq : sc.n = 2 * m
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  n_zero_product : N₀ = ∏ Q ∈ Qs, (Q : ℕ)
  bounding_formula : ∀ n, rho_image_in_adjoin n = w.m0 * N₀ * 2 ^ e n * v₁
  rho_image_in_ball_2 : rho_image_in_ball = rho_image_in_adjoin (2 * m)
  height_pos_2 : ∀ n, 0 < rho_image_in_adjoin n
  v_one_def : v₁ = ⌈sc.T ^ c_i_in_E⌉₊
  tendsto_bound : ∀ n ≤ 2 * m, sc.T ^ c_i_in_E * (q₀ : ℝ) ^ (((n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ 2 ^ e n
  equiv_monotone_scale : ∀ n ≤ 2 * m, e n ≤ e (2 * m)
  h_approx_bound_3 : ∀ n ≤ 2 * m,
    Real.log (w.m0 * 2 ^ e n * v₁) ≤ ((n : ℝ) + 1) * Real.log q₀ / (Fintype.card w.D : ℝ) + (2 * c_i_in_E + 3) * ℓ
  c_le_m : c' ≤ m
  ell_ge_two : 2 ≤ ℓ
  Y_sandwich_bound : sc.Y ≤ 4 * sc.lo
  full_approximation_property : w.full_approximation_property_field_sieve_construction c' sc g
  bound_le_S : w.supported_by_K_only ≤ ℓ
  h_log_bound : Real.log sc.Y ≤ ℓ
  ell_le_m : ℓ ≤ m
  ell_pow_le_m : ℓ ^ c ≤ m
  eta_bound_5 : g.η ≤ ((m : ℝ) ^ c')⁻¹
  exp_bound_2 : (m : ℝ) ^ c' ≤ Real.exp (Lp * g.η)
  exp_growth_bound : 4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η)
  m_pow_le_t : (m : ℝ) ^ c' ≤ sc.T
  bound_le_q_pow_k : sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ rho_image_in_ball
  log_bound_6 : Real.log rho_image_in_ball ≤ m * ℓ ^ 2
  h_sieve_bound_6 : ∀ n ≤ 2 * m, sc.Y * (g.β * sc.T) ^ c' ≤ rho_image_in_adjoin n ∧ Real.exp (ℓ ^ c) ≤ rho_image_in_adjoin n
  param_estimates : w.full_approximation_property_field_sieve_construction c_i_in_E sc g
  eta_lower_bound : sc.T⁻¹ ≤ g.η
  frob_density_one : (q₀ : ℕ) ∈ totally_split_primes_set L
  q_le_two_x : (q₀ : ℝ) ≤ sc.T
  lower_monotone_in_level : g.K ≤ 2 * Lp
  exp_upper_bound_4 : Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  exp_bounds : q₀ * (1 - 6 / (m : ℝ)) ≤ Real.exp (Lp * g.η) ∧ Real.exp (Lp * g.η) ≤ q₀ * (1 - 4 / (m : ℝ))
  prob_independence : ∀ Q ∈ Qs, good_function_structure_probabilistic_independence_bounds L Q
  q_bounds : ∀ Q ∈ Qs, ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 < Q ∧ (Q : ℝ) ≤ 4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2
  cardinality_bound_3 : (4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ^ Fintype.card w.D ≤ sc.T
  h_approx_bound_24 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ (c_i_in_E * (2 * m + 2)) ≤ N₀
  card_mul_bound : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ sc.T
  symbol_upper_bound : (m : ℝ) ^ (c' * c_i_in_E) ≤ g.β
  main_height_sum_bound : 2 * (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * Real.log rho_image_in_ball +
      (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * ℓ ^ c +
      (m : ℝ) ^ c' * m * (m * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * ℓ ^ c ≤ sc.G
  depth_le : c * (m * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  galois_approx_bound_3 : 2 * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  t_le_t_prime : sc.T ≤ T'
  inverse_t_bound : T'⁻¹ ≤ sc.e
  field_setup_2 : w.scaled_approximation_condition_field_sieve_construction cH sc g T'
  beta_t_pow_bound : (g.β * T') ^ cH ≤ sc.G
  tau_bound : sc.τ ≤ (T' ^ cH)⁻¹
  beta_inv_bound : g.β⁻¹ ≤ sc.τ
  parameter_upper_bound : sc.Y ^ (2 * m) * (g.β * T') ^ cH ≤ rho_image_in_ball
  sieve_upper_bound_3 : ∀ n ≤ 2 * m, sc.Y * (g.β * T') ^ cH ≤ rho_image_in_adjoin n
  log_q_bound_2 : Real.log q₀ ≤ Lp * g.η + 7 / m
  eta_upper_bound : g.η ≤ (m : ℝ)⁻¹
  log_T_bound : Real.log sc.T ≤ ℓ
  h_log_bound_22 : Real.log (g.β * sc.T) ≤ ℓ
  exp_lower_bound : 2 ≤ Real.exp (Lp * g.η)
  galois_approx_bound : 32 * c * m ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2

set_option maxHeartbeats 800000 in
theorem exists_log_bound_for_prime_enumeration (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : unbounded_heights_exist L)
    (c c' c_i_in_E cH : ℕ) (hc : 1 ≤ c) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ B : ℕ, ∃ D : ℝ, ∀ᶠ m : ℕ in Filter.atTop, ∀ q₀ : Nat.Primes,
      (q₀ : ℕ) ∈ totally_split_primes_set L → (m : ℝ) ^ (2 * A - 1) ≤ q₀ → (q₀ : ℝ) ≤ (m : ℝ) ^ (2 * B) →
      ∃ (w : main_construction_data_additive_combinatorics_sieve L) (P : field_construction_data_field_galois_approximation_2 w c c' c_i_in_E cH m q₀), P.ℓ ≤ D * Real.log m := by
  obtain ⟨lie_algebra_map_abbrev, tower_degree_lower_bound⟩ : ∃ n : ℕ, n = Module.finrank ℚ L := ⟨_, rfl⟩
  have moller_column_decomposition : 1 ≤ lie_algebra_map_abbrev := tower_degree_lower_bound ▸ Module.finrank_pos; obtain ⟨bounded_prime_existence, submatrix_from_rows⟩ : ∃ n : ℕ, n = c' + c_i_in_E + 1 := ⟨_, rfl⟩
  obtain ⟨h_b_le_power, h_nonneg_2⟩ : ∃ n : ℕ, n = 4 * (bounded_prime_existence + 1) + bounded_prime_existence * cH + c' * c_i_in_E + c' + c_i_in_E := ⟨_, rfl⟩
  obtain ⟨W, zero_le_w_mul_d⟩ : ∃ n : ℕ, n = (h_b_le_power + bounded_prime_existence) * (c' + c_i_in_E + cH) := ⟨_, rfl⟩
  obtain ⟨dc_condition, hBg⟩ : ∃ n : ℕ, n = W + h_b_le_power + c + c' + 5 := ⟨_, rfl⟩
  obtain ⟨w_nat_param, h_morphism_eval_2⟩ : ∃ n : ℕ, n = bounded_prime_existence * cH + bounded_prime_existence := ⟨_, rfl⟩
  obtain ⟨integer_matrix_one, coordinate_satisfies_H⟩ : ∃ n : ℕ, n = w_nat_param * (lie_algebra_map_abbrev + 1) := ⟨_, rfl⟩
  obtain ⟨power_p_minus_one_in_closure, hz3⟩ : ∃ n : ℕ, n = w_nat_param * (3 * lie_algebra_map_abbrev) := ⟨_, rfl⟩
  obtain ⟨four_vector_interleave, h_z_support⟩ : ∃ n : ℕ, n = w_nat_param * (4 * lie_algebra_map_abbrev + 1) := ⟨_, rfl⟩
  have h_le_5 : integer_matrix_one ≤ four_vector_interleave := by rw [coordinate_satisfies_H, h_z_support]; exact Nat.mul_le_mul_left _ (by omega)
  have h_power_p_le_interleave : power_p_minus_one_in_closure ≤ four_vector_interleave := by rw [hz3, h_z_support]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨n_witness, h_2⟩ : ∃ n : ℕ, n = (dc_condition + bounded_prime_existence) * 20 + four_vector_interleave + 1 := ⟨_, rfl⟩
  have implies_sum_bounds : (h_b_le_power + 1) * c' ≤ W := by rw [zero_le_w_mul_d]; exact Nat.mul_le_mul (by omega) (by omega)
  have inv_decomp_hypotheses : (h_b_le_power + 1) * c_i_in_E ≤ W := by rw [zero_le_w_mul_d]; exact Nat.mul_le_mul (by omega) (by omega)
  have h_w_plus_one : (h_b_le_power + bounded_prime_existence) * cH ≤ W := by rw [zero_le_w_mul_d]; exact Nat.mul_le_mul (by omega) (by omega)
  have hA1 : 1 ≤ bounded_prime_existence := by omega
  obtain ⟨term_qmszhx, C, valuation_compat_2, volume_real_thin_eq⟩ :=
    galois_field_asymptotic_existence L (A := (n_witness : ℝ)) (by exact_mod_cast (by omega : 0 < n_witness))
  obtain ⟨w, h_cont_diff_8⟩ := hW C; obtain ⟨height_bound_sum_elim, hBt⟩ : ∃ n : ℕ, n = ⌈term_qmszhx⌉₊ := ⟨_, rfl⟩
  obtain ⟨Z₀, zero_set_exists⟩ := prime_product_approximation L
  refine ⟨c + c' + 3, by omega, fun B => ?_⟩
  obtain ⟨majorant_bound_xkt, h_ball_bound_3⟩ : ∃ n : ℕ, n = (4 * B + 5) * lie_algebra_map_abbrev + 2 * B + c + c' + 8 := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ n : ℕ, n = majorant_bound_xkt * (h_b_le_power + 1) := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ n : ℕ, n = majorant_bound_xkt * (height_bound_sum_elim + 1 + W) := ⟨_, rfl⟩
  obtain ⟨is_clearable_by_scaling, h_clearable_product⟩ : ∃ n : ℕ, n = p1 + p2 + majorant_bound_xkt + 4 * B + 2 * c_i_in_E + 20 := ⟨_, rfl⟩
  refine ⟨is_clearable_by_scaling, ?_⟩
  have h_tendsto_pow : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ majorant_bound_xkt) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by omega : majorant_bound_xkt ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h_tendsto_pow.eventually (volume_real_thin_eq w h_cont_diff_8), log_pow_le_linear_eventually (is_clearable_by_scaling : ℝ) c,
    Filter.eventually_ge_atTop (200 + 8 * c + c' + lie_algebra_map_abbrev + ⌈w.supported_by_K_only ^ 10⌉₊ + ⌈C⌉₊ + ⌈Z₀⌉₊ + 8 * w.m0 +
      ⌈Real.exp w.supported_by_K_only⌉₊)] with m hxm hlc hmN
  intro q₀ hsplit prime_lt_two_mul prime_lt_two_mul_2
  have h_pow_bound_17 : (200 : ℝ) ≤ m := by exact_mod_cast (by omega : 200 ≤ m)
  have h_eight_c_le_m : 8 * (c : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * c ≤ m)
  have h_c_prime_one : c' ≤ m := by omega
  have hdm : (lie_algebra_map_abbrev : ℝ) ≤ m := by exact_mod_cast (by omega : lie_algebra_map_abbrev ≤ m)
  have log_pow_ineq : w.supported_by_K_only ^ 10 ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈w.supported_by_K_only ^ 10⌉₊ ≤ m))
  have index_membership_2 : C ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈C⌉₊ ≤ m))
  have h_z0_le_m : Z₀ ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Z₀⌉₊ ≤ m))
  have exp_supported_le_m : Real.exp w.supported_by_K_only ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp w.supported_by_K_only⌉₊ ≤ m))
  have h_eight_m0_le_m : 8 * (w.m0 : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * w.m0 ≤ m)
  have hu1 : (1 : ℝ) ≤ m := by linarith only [h_pow_bound_17]
  have hu0 : (0 : ℝ) < m := by linarith only [h_pow_bound_17]
  have power_in_span_2 : ∀ n : ℕ, (1 : ℝ) ≤ (m : ℝ) ^ n := fun n => one_le_pow₀ hu1
  have u_pos : ∀ n : ℕ, (0 : ℝ) < (m : ℝ) ^ n := fun n => pow_pos hu0 n
  have w_u_le_one : ∀ i j : ℕ, i ≤ j → (m : ℝ) ^ i ≤ (m : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have log_u_bound_2 : 1 ≤ Real.log m := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9, h_pow_bound_17])
  have eta_in_interval : (4 : ℝ) ≤ m := by linarith only [h_pow_bound_17]
  have h_four_m_sq : 4 * (m : ℝ) * m ≤ (m : ℝ) ^ 4 := power_log_inequalities.four_m_sq_le_m_pow_four eta_in_interval
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (m : ℝ) ^ majorant_bound_xkt := ⟨_, rfl⟩
  rw [← hT] at hxm
  have analytic_approx_3 : 1 ≤ T := by rw [hT]; exact power_in_span_2 majorant_bound_xkt
  have valuation_subring_integral : 0 < T := by linarith only [analytic_approx_3]
  have h_t_upper_bound : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ analytic_approx_3 h
  have h_t_pos_2 : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos valuation_subring_integral n
  have one_le_pow_11 : ∀ n : ℕ, 1 ≤ T ^ n := fun n => one_le_pow₀ analytic_approx_3
  have hu_basis : ∀ n : ℕ, n ≤ majorant_bound_xkt → (m : ℝ) ^ n ≤ T := fun n h => by rw [hT]; exact w_u_le_one n majorant_bound_xkt h
  have m_le_t : (m : ℝ) ≤ T := by have := hu_basis 1 (by omega); rwa [pow_one] at this
  have h_zpow_nonneg_2 : 200 ≤ T := by linarith only [h_pow_bound_17, m_le_t]
  have h_one_le_t : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by have := h_t_upper_bound 1 n h; rwa [pow_one] at this
  have h_m_pow_three_le_t : (m : ℝ) ^ 3 ≤ T := hu_basis 3 (by omega); have h_m_pow4_le_t : (m : ℝ) ^ 4 ≤ T := hu_basis 4 (by omega)
  have zero_character_bounded_denominator : (0 : ℝ) < q₀ := by exact_mod_cast q₀.2.pos
  have h_q_ge_one_2 : (1 : ℝ) ≤ q₀ := by exact_mod_cast q₀.2.one_lt.le
  have h_q_exists_4 : (q₀ : ℝ) ≤ T := prime_lt_two_mul_2.trans (hu_basis _ (by omega))
  have h_power_le_q : (m : ℝ) ^ (c + c' + 4) ≤ ((q₀ : ℕ) : ℝ) := (w_u_le_one _ _ (by omega)).trans prime_lt_two_mul
  have h_log_le_q : 0 ≤ Real.log q₀ := Real.log_nonneg h_q_ge_one_2
  have h_hgq : Real.log q₀ ≤ ((2 * B : ℕ) : ℝ) * Real.log m := by
    have := Real.log_le_log zero_character_bounded_denominator prime_lt_two_mul_2; rwa [Real.log_pow] at this
  have h_power_ineq_3 : 50 * (m : ℝ) ^ (c' + 1) ≤ T := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (50 : ℝ) ≤ m) (u_pos (c' + 1)).le
    have h2 : (m : ℝ) * (m : ℝ) ^ (c' + 1) = (m : ℝ) ^ (c' + 2) := by ring
    have h3 := hu_basis (c' + 2) (by omega)
    linarith only [h1, h2, h3]
  obtain ⟨η, Lp, K, h_cc_nonzero, h_eta_le, h_cross_result, h_ball_subset, h_bounded_dependence_3, h_j_pow_eq_w_pow, h_lift_decomposition, coord_i_le_k_sq, field_construction, h_uniformization, vr_ge_two, hKL, htop, k_exp_bound,
    h_log_bound_54⟩ := existence_of_exponential_approximation_field_galois_approximation c c' h_pow_bound_17 h_power_ineq_3 h_power_le_q
  have h_e_eq_zero : 0 < Real.exp (Lp * η) := Real.exp_pos _
  have q_exists : Real.exp (Lp * η) ≤ q₀ :=
    coord_i_le_k_sq.trans (mul_le_of_le_one_right zero_character_bounded_denominator.le (by have h := one_div_pos.2 valuation_subring_integral; linarith only [h]))
  have h_e_le_t : Real.exp (Lp * η) ≤ T := q_exists.trans h_q_exists_4
  have implies_euclidean_plane : Real.exp (Lp * η) ≤ 2 * (m : ℝ) ^ (2 * B) := by linarith only [q_exists, prime_lt_two_mul_2, u_pos (2 * B)]
  obtain ⟨exp_bound_3, opaque_proposition_trivial_proof_2⟩ := power_log_inequalities.E_and_K_le_T_from_power_bounds (E := Real.exp (K * η)) (K := (K : ℝ)) h_pow_bound_17 zero_character_bounded_denominator prime_lt_two_mul_2
    (hu_basis _ (by omega)) (hu_basis _ (by omega)) k_exp_bound h_log_bound_54
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (is_clearable_by_scaling : ℝ) * Real.log m := ⟨_, rfl⟩
  have log_bound_7 : ∀ N : ℕ, N ≤ is_clearable_by_scaling → (N : ℝ) * Real.log m ≤ ℓ := fun N h => by
    rw [hℓ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith only [log_u_bound_2])
  have clearable_bound : ∀ N : ℕ, N ≤ is_clearable_by_scaling → (N : ℝ) ≤ ℓ := fun N h =>
    (le_mul_of_one_le_right (Nat.cast_nonneg N) log_u_bound_2).trans (log_bound_7 N h)
  have height_bound_9 : 2 ≤ ℓ := by have := clearable_bound 2 (by omega); push_cast at this; linarith only [this]
  have h_one_le_l : 1 ≤ ℓ := by linarith only [height_bound_9]
  have nonneg_l : 0 ≤ ℓ := by linarith only [h_one_le_l]
  have h_continuous : ℓ ^ c ≤ m := by rw [hℓ]; exact hlc
  have h_ell_le_pow : ℓ ≤ ℓ ^ c := le_self_pow₀ h_one_le_l (by omega); have kaehler_diff_delta : ℓ ≤ m := h_ell_le_pow.trans h_continuous
  have kaehler_diff_eq_kappa : (2 * c_i_in_E + 11 : ℝ) ≤ ℓ := by
    have := clearable_bound (2 * c_i_in_E + 11) (by omega); push_cast at this; linarith only [this]
  have log_m_le_l : Real.log m ≤ ℓ := by have := log_bound_7 1 (by omega); rwa [Nat.cast_one, one_mul] at this
  have h_log_q_le_l : Real.log q₀ ≤ ℓ := h_hgq.trans (log_bound_7 _ (by omega))
  have log_bound_by_l : ∀ j : ℕ, majorant_bound_xkt * j ≤ is_clearable_by_scaling → Real.log (T ^ j) ≤ ℓ := fun j hj => by
    rw [hT, ← pow_mul, Real.log_pow]; exact log_bound_7 _ hj
  have h_log_abs_norm : Real.log T ≤ ℓ := by have := log_bound_by_l 1 (by omega); rwa [pow_one] at this
  have h_log_decay_bound : Real.log (T ^ h_b_le_power * T) ≤ ℓ := by rw [← pow_succ]; exact log_bound_by_l _ (by omega)
  have h_m_sq_le_cube : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := power_log_inequalities.m_l_sq_le_m_cube nonneg_l kaehler_diff_delta
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = (T ^ w_nat_param)⁻¹ := ⟨_, rfl⟩
  have hζ1 : ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow_11 w_nat_param)
  have h_power_le_zeta : T ^ (-((n_witness : ℝ) / (3 * (Module.finrank ℚ L : ℝ)))) ≤ ζ := by
    rw [hζ, ← tower_degree_lower_bound]; exact power_log_inequalities.power_neg_div_le_inv_power analytic_approx_3 moller_column_decomposition (by omega)
  obtain ⟨w', ω, tau_membership_condition, h_bound_64, h_existence_4, h_extra_33, of_target_result, hxm_last_condition, h_conj_condition, h_comp_diff, hΛ⟩ := hxm ζ h_power_le_zeta hζ1
  rw [Real.rpow_natCast] at of_target_result
  rw [← tower_degree_lower_bound] at hΛ
  have hYW : T ^ W ≤ (tau_membership_condition : ℝ) := (h_t_upper_bound W n_witness (by omega)).trans of_target_result; have h_one_le_pow_12 : 1 ≤ T ^ W := one_le_pow_11 W
  have one_le_tau : (1 : ℝ) ≤ tau_membership_condition := h_one_le_pow_12.trans hYW
  obtain ⟨h_product_bound_5, h_power_log_result, h_product_bound_9⟩ := power_log_inequalities.power_product_bounds (W := W) (height_bound_sum_elim := height_bound_sum_elim) (by linarith only [h_zpow_nonneg_2]) one_le_tau hxm_last_condition
    (by rw [hBt]; exact Nat.le_ceil term_qmszhx)
  have tau_lower_bound : (1 : ℝ) ≤ 2 * tau_membership_condition := by linarith only [one_le_tau]
  have h_log_bound_20 : Real.log (2 * (tau_membership_condition : ℝ) * T ^ W) ≤ ℓ :=
    (Real.log_le_log h_product_bound_5 h_power_log_result).trans (log_bound_by_l _ (by omega))
  have h_log_y_eq : Real.log (2 * (tau_membership_condition : ℝ)) ≤ ℓ :=
    (Real.log_le_log (by linarith only [tau_lower_bound]) h_product_bound_9).trans h_log_bound_20
  have five_times_bound : T ^ ((dc_condition + bounded_prime_existence) * 20) ≤ ω.Λ := by
    rw [hζ, inv_pow, ← pow_mul, ← coordinate_satisfies_H] at hΛ
    exact power_log_inequalities.power_le_bound_from_chain analytic_approx_3 valuation_compat_2 (index_membership_2.trans m_le_t) (by omega) of_target_result hΛ
  have log_height_bound_13 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (tau_membership_condition : ℝ)) ≤ T := by
    push_cast; exact power_log_inequalities.two_mx_le_T (by linarith only [h_pow_bound_17]) (h_log_y_eq.trans kaehler_diff_delta) h_m_pow_three_le_t
  have h_periodicity_bound : T ^ W ≤ T ^ dc_condition := h_t_upper_bound _ _ (by omega)
  have h_w_component_2 : T ^ W ≤ ω.Λ := (h_t_upper_bound _ _ (by omega)).trans five_times_bound
  have c_lt_length : w'.supported_by_K_only ^ 10 ≤ T := by rw [h_existence_4]; exact log_pow_ineq.trans m_le_t
  rw [hζ] at h_conj_condition
  obtain ⟨sc, sc₁, g, h_sieve_context, h_divided_power_eq, sieve_cond, sieve_remaining, h_sieve_prop, h_eval_poly_equiv, sieve_witness, h_last_16, one_minus_omega_ne, one_mem_n, h_one_in_sup, h_aeval_invariance, fderiv_bound, h_one_minus_nonzero,
    h_sieve_component, x0_lower_bound, deriv_adjoin, h_remainder_14, h_le_add, snd_3, sieve_card_bound⟩ := diophantine_approximation_existence.main_diophantine_approximation_existence (h_b_le_power := h_b_le_power) (dc_condition := dc_condition) (W := W) (w_nat_param := w_nat_param) w' ω h_zpow_nonneg_2 hA1
    (by omega) (by omega) (by omega) (by omega : 1 ≤ m) h_comp_diff log_height_bound_13
    (by linarith only [h_log_y_eq, kaehler_diff_delta, m_le_t]) five_times_bound h_cc_nonzero h_eta_le opaque_proposition_trivial_proof_2 exp_bound_3 hYW h_w_component_2 h_conj_condition c_lt_length
  have hP1 : (T ^ h_b_le_power * T) ^ c' ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact h_t_upper_bound _ _ implies_sum_bounds
  have hP2 : (T ^ h_b_le_power * T) ^ c_i_in_E ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact h_t_upper_bound _ _ inv_decomp_hypotheses
  have h_theta_2 : (T ^ h_b_le_power * T ^ bounded_prime_existence) ^ cH ≤ T ^ W := by rw [← pow_add, ← pow_mul]; exact h_t_upper_bound _ _ h_w_plus_one
  have h_mem_4 : T ≤ T ^ bounded_prime_existence := h_one_le_t bounded_prime_existence hA1
  have pow_le_pow_2 : (T ^ bounded_prime_existence) ^ cH ≤ T ^ h_b_le_power := by rw [← pow_mul]; exact h_t_upper_bound _ _ (by omega)
  have scaled_approx_condition : w'.scaled_approximation_condition_field_sieve_construction cH sc g (T ^ bounded_prime_existence) :=
    snd_3 cH (T ^ bounded_prime_existence) h_mem_4 pow_le_pow_2 h_theta_2
      (by rw [← pow_mul]; exact inv_anti₀ (h_t_pos_2 _) (h_t_upper_bound _ _ (by omega)))
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : ℝ, Z = ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨m_pow_four_le_z, h_power_bounds⟩ := power_log_inequalities.power_bounds_from_q_bound eta_in_interval h_q_ge_one_2 prime_lt_two_mul_2
  rw [← one_point_weighted_sum_probabilistic_independence_bounds] at m_pow_four_le_z h_power_bounds
  have witt_map_eq_2 : (m : ℝ) ≤ Z := by
    have := w_u_le_one 1 4 (by omega); rw [pow_one] at this; exact this.trans m_pow_four_le_z
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (2 * (tau_membership_condition : ℝ) * T ^ W) ^ (2 * m + 2) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le tau_lower_bound h_one_le_pow_12)
  have h_log_x_ge_one : Real.log X ≤ (2 * m + 2) * ℓ := by
    rw [hX, Real.log_pow]; push_cast
    exact mul_le_mul_of_nonneg_left h_log_bound_20 (by positivity)
  have h_log_le_z : Real.log X ≤ Z := power_log_inequalities.x_le_Z_via_bounds eta_in_interval kaehler_diff_delta h_log_x_ge_one m_pow_four_le_z
  obtain ⟨Qs, hQs, h_exp_decay_bound, hNX⟩ := zero_set_exists Z X (h_z0_le_m.trans witt_map_eq_2) hX1 h_log_le_z
  obtain ⟨N₀, hN₀⟩ : ∃ n : ℕ, n = ∏ Q ∈ Qs, (Q : ℕ) := ⟨_, rfl⟩
  rw [← hN₀] at h_exp_decay_bound hNX
  have product_positive : 0 < N₀ := by rw [hN₀]; exact Finset.prod_pos fun Q _ => Q.2.pos
  have h_n0_pos : (0 : ℝ) < N₀ := by exact_mod_cast product_positive
  obtain ⟨h_analytic_data_2, h_nilpotent_3, exp_nilpotent, exp_nilpotent_intertiner⟩ :=
    power_log_inequalities.multiple_bounds_from_power_condition (N := (N₀ : ℝ)) analytic_approx_3 one_le_tau (by rw [← hX]; exact h_exp_decay_bound)
  have h_exp_log_eq : Real.exp (ℓ ^ c) ≤ N₀ := exp_nilpotent_intertiner _ h_continuous
  have hcard : (Fintype.card w'.D : ℝ) = lie_algebra_map_abbrev := by exact_mod_cast w'.card_D_eq_finrank.trans tower_degree_lower_bound.symm
  have h_card_eq_degree : (1 : ℝ) ≤ Fintype.card w'.D := by rw [hcard]; exact_mod_cast moller_column_decomposition
  have h_one_le_m0 : (1 : ℝ) ≤ w'.m0 := by exact_mod_cast w'.entropy_admissible.h_m0_pos_2
  have entropy_subadditive : Real.log (8 * (w'.m0 : ℝ)) ≤ ℓ :=
    (Real.log_le_log (by linarith only [h_one_le_m0]) (by rw [h_extra_33]; exact h_eight_m0_le_m)).trans log_m_le_l
  obtain ⟨e, v₁, rho_image_in_adjoin, hv₁, h_coeff_bounded, h_last_bound_3, h_u_fourth_bound, h_extra_condition, log_bounded_by_z, h_last_component_15, h_last_13⟩ :=
    power_log_inequalities.exists_monotone_sequence_bound (a := c_i_in_E) h_card_eq_degree analytic_approx_3 h_q_ge_one_2 w'.entropy_admissible.h_m0_pos_2 product_positive entropy_subadditive h_log_abs_norm
  obtain ⟨rho_image_in_ball, h_choose_property⟩ : ∃ n : ℕ, n = rho_image_in_adjoin (2 * m) := ⟨_, rfl⟩
  have h_n_le_rho : (N₀ : ℝ) ≤ rho_image_in_ball := by rw [h_choose_property]; exact h_last_component_15 _
  have h_module_conversion : (1 : ℝ) ≤ rho_image_in_ball := (by exact_mod_cast product_positive : (1 : ℝ) ≤ N₀).trans h_n_le_rho
  have log_rho_bound_2 : Real.log rho_image_in_ball ≤ m * ℓ ^ 2 := by
    have cons_le_sum_pairs : (0 : ℝ) < v₁ := by rw [hv₁]; exact_mod_cast Nat.ceil_pos.2 (h_t_pos_2 c_i_in_E)
    have h_pow_pos_3 : (0 : ℝ) < (w'.m0 : ℝ) * 2 ^ e (2 * m) * v₁ :=
      mul_pos (mul_pos (by linarith only [h_one_le_m0]) (by positivity)) cons_le_sum_pairs
    have h3 := log_bounded_by_z (2 * m)
    push_cast at h3
    rw [h_choose_property, h_last_13]
    exact power_log_inequalities.log_NA_le_m_l_sq h_n0_pos h_pow_pos_3 (by linarith only [m_pow_four_le_z, u_pos 4]) hX1 h_card_eq_degree hNX h_power_bounds
      (by rw [Real.log_pow]; exact log_bound_7 _ (by omega)) h_log_x_ge_one h_log_le_q h_log_q_le_l hu1 h3 kaehler_diff_eq_kappa
  have log_rho_nonneg_2 : 0 ≤ Real.log rho_image_in_ball := Real.log_nonneg h_module_conversion
  have log_rho_le_t : Real.log rho_image_in_ball ≤ T := (log_rho_bound_2.trans h_m_sq_le_cube).trans h_m_pow_three_le_t
  have h_unit_decomposition : (Fintype.card w'.D : ℝ) * (m * ℓ ^ 2) ≤ T := by
    rw [hcard]
    have h1 := mul_le_mul hdm h_m_sq_le_cube (by positivity) hu0.le
    have h2 : (m : ℝ) * (m : ℝ) ^ 3 = (m : ℝ) ^ 4 := by ring
    linarith only [h1, h2, h_m_pow4_le_t]
  have pow_le_pow_bound_2 : (4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ^ Fintype.card w'.D ≤ T := by
    rw [← one_point_weighted_sum_probabilistic_independence_bounds, w'.card_D_eq_finrank, ← tower_degree_lower_bound]
    calc (4 * Z) ^ lie_algebra_map_abbrev ≤ ((m : ℝ) ^ (4 * B + 5)) ^ lie_algebra_map_abbrev :=
          pow_le_pow_left₀ (by linarith only [m_pow_four_le_z, u_pos 4]) h_power_bounds lie_algebra_map_abbrev
      _ = (m : ℝ) ^ ((4 * B + 5) * lie_algebra_map_abbrev) := by rw [← pow_mul]
      _ ≤ T := hu_basis _ (by omega)
  have cubic_bound_6 : 32 * (c : ℝ) * m ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 := by
    rw [← one_point_weighted_sum_probabilistic_independence_bounds]
    have := mul_le_mul_of_nonneg_right h_eight_c_le_m hu0.le
    linarith only [this, h_four_m_sq, m_pow_four_le_z]
  have h_intro_102 : w.supported_by_K_only ≤ ℓ := by
    calc w.supported_by_K_only = Real.log (Real.exp w.supported_by_K_only) := (Real.log_exp _).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos _) exp_supported_le_m
      _ ≤ ℓ := log_m_le_l
  have h_product_pos : ∀ j : ℕ, 0 ≤ (T ^ h_b_le_power * T) ^ j := fun j => (pow_pos (mul_pos (h_t_pos_2 h_b_le_power) valuation_subring_integral) j).le
  have pow_pos_le : 0 ≤ (T ^ h_b_le_power * T ^ bounded_prime_existence) ^ cH := (pow_pos (mul_pos (h_t_pos_2 h_b_le_power) (h_t_pos_2 bounded_prime_existence)) cH).le
  refine ⟨w', {
      sc := sc, sc₁ := sc₁, g := g, Lp := Lp, ℓ := ℓ, T' := T ^ bounded_prime_existence, Qs := Qs, N₀ := N₀, e := e,
      v₁ := v₁, rho_image_in_adjoin := rho_image_in_adjoin, rho_image_in_ball := rho_image_in_ball,
      n_eq := h_divided_power_eq, n₁ := one_mem_n, ω₁ := one_minus_omega_ne.trans h_sieve_context.symm, T₁ := h_one_in_sup.trans sieve_cond.symm,
      e₁ := h_aeval_invariance.trans sieve_remaining.symm, τ₁ := fderiv_bound.trans h_sieve_prop.symm, G₁ := h_one_minus_nonzero.trans h_eval_poly_equiv.symm,
      lo₁ := h_sieve_component.trans sieve_witness.symm, Y₁ := x0_lower_bound.trans h_last_16.symm,
      n_zero_product := hN₀, bounding_formula := h_coeff_bounded, rho_image_in_ball_2 := h_choose_property, height_pos_2 := h_last_bound_3, v_one_def := by rw [sieve_cond]; exact hv₁,
      tendsto_bound := fun n _ => by rw [sieve_cond]; exact h_u_fourth_bound n, equiv_monotone_scale := fun n hn => h_extra_condition hn,
      h_approx_bound_3 := fun n _ => log_bounded_by_z n, c_le_m := h_c_prime_one, ell_ge_two := height_bound_9,
      Y_sandwich_bound := by rw [h_last_16, sieve_witness]; linarith only [one_le_tau], full_approximation_property := sieve_card_bound c' (by omega) hP1,
      bound_le_S := by rw [h_existence_4]; exact h_intro_102, h_log_bound := by rw [h_last_16]; exact h_log_y_eq, ell_le_m := kaehler_diff_delta, ell_pow_le_m := h_continuous,
      eta_bound_5 := by rw [h_remainder_14]; exact h_cross_result, exp_bound_2 := by rw [h_remainder_14]; exact h_uniformization,
      exp_growth_bound := by
        rw [deriv_adjoin, h_remainder_14, h_le_add]
        calc 4 * ((m : ℝ) ^ 2 * (T ^ h_b_le_power * Real.exp (Lp * η) * (m : ℝ) ^ c)) =
              T ^ h_b_le_power * (4 * (m : ℝ) ^ (c + 2) * Real.exp (Lp * η)) := by ring
          _ ≤ T ^ h_b_le_power * Real.exp (K * η) := mul_le_mul_of_nonneg_left htop (h_t_pos_2 h_b_le_power).le,
      m_pow_le_t := by rw [sieve_cond]; exact hu_basis c' (by omega),
      bound_le_q_pow_k := by rw [h_last_16, deriv_adjoin, sieve_cond]; exact (h_nilpotent_3 _ (h_product_pos c') hP1).trans h_n_le_rho, log_bound_6 := log_rho_bound_2,
      h_sieve_bound_6 := fun n _ => by
        rw [h_last_16, deriv_adjoin, sieve_cond]
        exact ⟨(exp_nilpotent _ (h_product_pos c') hP1).trans (h_last_component_15 n), h_exp_log_eq.trans (h_last_component_15 n)⟩,
      param_estimates := sieve_card_bound c_i_in_E (by omega) hP2, eta_lower_bound := by rw [sieve_cond, h_remainder_14]; exact h_bounded_dependence_3, frob_density_one := hsplit,
      q_le_two_x := by rw [sieve_cond]; exact h_q_exists_4, lower_monotone_in_level := by rw [h_le_add]; exact hKL, exp_upper_bound_4 := by rw [h_remainder_14, sieve_cond]; exact coord_i_le_k_sq,
      exp_bounds := by rw [h_remainder_14]; exact ⟨h_j_pow_eq_w_pow, h_lift_decomposition⟩, prob_independence := fun Q hQ => (hQs Q hQ).1,
      q_bounds := fun Q hQ => by rw [← one_point_weighted_sum_probabilistic_independence_bounds]; exact ⟨(hQs Q hQ).2.1, (hQs Q hQ).2.2⟩,
      cardinality_bound_3 := by rw [sieve_cond]; exact pow_le_pow_bound_2,
      h_approx_bound_24 := by
        rw [h_last_16, deriv_adjoin, sieve_cond, pow_mul (T ^ h_b_le_power * T) c_i_in_E]
        exact h_analytic_data_2 _ (pow_nonneg (h_product_pos c_i_in_E) _) (pow_le_pow_left₀ (h_product_pos c_i_in_E) hP2 _),
      card_mul_bound := by rw [sieve_cond]; exact h_unit_decomposition,
      symbol_upper_bound := by
        rw [deriv_adjoin]; exact (pow_le_pow_left₀ hu0.le m_le_t _).trans (h_t_upper_bound _ _ (by omega)),
      main_height_sum_bound := by
        rw [deriv_adjoin, h_remainder_14, h_eval_poly_equiv]
        exact (polynomial_inequality_bound_additive_combinatorics_sieve_4 hu0.le m_le_t (by linarith only [h_zpow_nonneg_2]) h_e_eq_zero.le h_e_le_t log_rho_nonneg_2 log_rho_le_t nonneg_l
          (h_continuous.trans m_le_t)).trans (h_t_upper_bound _ dc_condition (by omega)),
      depth_le := by
        rw [deriv_adjoin, h_remainder_14, sieve_cond]
        exact scaled_product_bound_additive_combinatorics_sieve (a := 2 * B) (by have h := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith only [h_eight_c_le_m, h]) hu0 (h_t_pos_2 h_b_le_power).le h_e_eq_zero.le implies_euclidean_plane (hu_basis _ (by omega)),
      galois_approx_bound_3 := by
        rw [deriv_adjoin, h_remainder_14, sieve_cond]
        exact power_log_inequalities.linear_pi_bound eta_in_interval (h_t_pos_2 h_b_le_power).le h_e_eq_zero.le implies_euclidean_plane (hu_basis _ (by omega)),
      t_le_t_prime := by rw [sieve_cond]; exact h_mem_4, inverse_t_bound := by rw [sieve_remaining], field_setup_2 := scaled_approx_condition,
      beta_t_pow_bound := by rw [deriv_adjoin, h_eval_poly_equiv]; exact h_theta_2.trans h_periodicity_bound,
      tau_bound := by rw [h_sieve_prop]; exact inv_anti₀ (pow_pos (h_t_pos_2 bounded_prime_existence) cH) pow_le_pow_2, beta_inv_bound := by rw [deriv_adjoin, h_sieve_prop],
      parameter_upper_bound := by rw [h_last_16, deriv_adjoin]; exact (h_nilpotent_3 _ pow_pos_le h_theta_2).trans h_n_le_rho,
      sieve_upper_bound_3 := fun n _ => by rw [h_last_16, deriv_adjoin]; exact (exp_nilpotent _ pow_pos_le h_theta_2).trans (h_last_component_15 n),
      log_q_bound_2 := by rw [h_remainder_14]; exact field_construction, eta_upper_bound := by rw [h_remainder_14]; exact h_ball_subset,
      log_T_bound := by rw [sieve_cond]; exact h_log_abs_norm, h_log_bound_22 := by rw [deriv_adjoin, sieve_cond]; exact h_log_decay_bound,
      exp_lower_bound := by rw [h_remainder_14]; exact vr_ge_two,
      galois_approx_bound := cubic_bound_6 }, hℓ.le⟩

end additive_combinatorics_sieve.Field.field_galois_approximation
