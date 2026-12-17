module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Proofs.power_log_inequalities
public import Proofs.log_power_inequalities

@[expose] public section

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.large_parameter_existence

structure large_parameter_constraints (A a aQ c₀ : ℝ) (c box_theta_transform vec_to_int : ℕ) (B C sub_approximation_closure : ℝ) (d D g : ℕ) (x : ℝ) : Prop where
  two : 2 ≤ x
  S_at_least_100_step_instance_bounds : 100 ≤ x ^ c₀
  card : ∀ n K : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → 1 ≤ K → (K : ℝ) ≤ x ^ aQ →
    ((K * (50 * n + 1) * 2 ^ g * d : ℕ) : ℝ) * 2 ^ (g + 1) ≤ x ^ c₀
  shift_preserves_span_pair : (2 : ℝ) ^ g ≤ (x ^ c₀) ^ ((1 : ℝ) / 4)
  eta_bound_9 : x ^ (-(2 * A + 8)) ≤ 1 / (2 : ℝ) ^ g
  power_decay_bound : x ^ (-(2 * A + 8)) ≤ 1 / 50
  power_bound_2 : x ^ aQ ≤ (x ^ c₀) ^ 7
  sqrt_bound_4 : Real.sqrt (x ^ aQ) ≤ x ^ (100 * c₀)
  approximation_implies_eventually_probabilistic_independence_bounds : (D : ℝ) * x ^ 3 ≤ x ^ c₀
  log_le_pow : Real.log x ≤ x ^ c₀
  low_rank_decomposition_circuit_complexity_encoding_3 : C ≤ x
  h_growth_bound_3 : 50 * x ^ (0.9 : ℝ) + 1 ≤ x
  pairing_map : x ^ a + 1 ≤ x ^ c
  n0_times_c0_cubed_bound : x ^ 3 ≤ x ^ c
  mod : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ lq : ℝ, lq ≤ 2 * x ^ 2 →
    lq + (2 * (g : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
        2 * Real.log (⌈max sub_approximation_closure 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ)) ≤ x ^ 3 ∧
      2 * (g : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
          2 * Real.log (⌈max sub_approximation_closure 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
        (100 * Real.log (max sub_approximation_closure 4) + 1) * n + Real.log x ^ 3
  lambda_at_least_100 : ∀ lie_bracket_eq_x : ℝ, lie_bracket_eq_x ≤ B * Real.log x → ∀ k : ℕ, (k : ℝ) ≤ x + 1 →
    k * lie_bracket_eq_x + 80 * c₀ * Real.log x ≤ x ^ 2
  h_log_bound_141 : ∀ log_house : ℝ, log_house ≤ B * Real.log x → 2 * log_house + 100 * c₀ * Real.log x ≤ x ^ c₀
  construct_sieve_object : ∀ lie_bracket_eq_x log_house h_lattice_le_t : ℝ, lie_bracket_eq_x ≤ B * Real.log x → log_house ≤ B * Real.log x → h_lattice_le_t ≤ B * Real.log x →
    ∀ k : ℕ, (k : ℝ) ≤ x + 1 → k * lie_bracket_eq_x + vec_to_int * (log_house + (box_theta_transform + 1) * h_lattice_le_t) ≤ x ^ 2

theorem support_element_bounds (A a aQ h_ring_hom_approx C sub_approximation_closure : ℝ) (d D : ℕ) (hA : 0 ≤ A) (h_span_ideal : 0 ≤ sub_approximation_closure) :
    ∃ c₀ : ℝ, h_ring_hom_approx ≤ c₀ ∧ 0 < c₀ ∧ ∀ box_theta_transform vec_to_int : ℕ, ∃ c : ℕ, box_theta_transform ≤ c ∧ (box_theta_transform + 1) * vec_to_int ≤ c ∧
      20 * (box_theta_transform + 2) ≤ c ∧ 50 * c₀ ≤ c ∧ 1000 * (⌈100 * c₀⌉₊ + 2) ≤ c ∧
      ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
        large_parameter_constraints A a aQ c₀ c box_theta_transform vec_to_int B C sub_approximation_closure d D (⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10) x := by
  open Filter Real spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.large_parameter_existence.asymptotic_log_power_lemmas spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.large_parameter_existence.power_bound_inequalities
    spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.large_parameter_existence.log_power_product_bounds in
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = max h_ring_hom_approx 0 + 8 * A + 40 + |aQ| := ⟨_, rfl⟩
  have hm := le_max_right h_ring_hom_approx 0
  have hm' := le_max_left h_ring_hom_approx 0
  have h_log_deriv := abs_nonneg aQ
  have le_abs_self_2 := le_abs_self aQ
  have h_iterate_ge_two : 8 * A + 40 ≤ c₀ := by linarith
  have mat_vec_eq_delta : |aQ| + 40 ≤ c₀ := by linarith
  have hc0 : 0 < c₀ := by linarith
  refine ⟨c₀, by linarith, hc0, fun box_theta_transform vec_to_int => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = box_theta_transform + (box_theta_transform + 1) * vec_to_int + 20 * (box_theta_transform + 2) + ⌈50 * c₀⌉₊ +
      1000 * (⌈100 * c₀⌉₊ + 2) + ⌈|a|⌉₊ + 3 := ⟨_, rfl⟩
  have scaled_lambda_le : 50 * c₀ ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil (50 * c₀)
    have h2 : ((⌈50 * c₀⌉₊ : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : ⌈50 * c₀⌉₊ ≤ c)
    linarith
  have analytic_equiv_property_implication : |a| + 3 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil |a|
    have h2 : ((⌈|a|⌉₊ + 3 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : ⌈|a|⌉₊ + 3 ≤ c)
    push_cast at h2
    linarith
  refine ⟨c, by omega, by omega, by omega, scaled_lambda_le, by omega, fun B => ?_⟩
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ x : ℝ in atTop,
      large_parameter_constraints A a aQ c₀ c box_theta_transform vec_to_int B C sub_approximation_closure d D (⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10) x := by
    filter_upwards [eventually_ge_atTop (2 ^ 11 : ℝ), eventually_ge_atTop C,
      eventually_ge_atTop (100 * Real.log (max sub_approximation_closure 4) + 4),
      power_exceeds_constant_eventually 100 c₀ hc0, power_exceeds_constant_eventually (D : ℝ) (c₀ - 3) (by linarith),
      power_exceeds_constant_eventually (2 ^ 23 * 51 * d : ℝ) (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)))
        (by norm_num; linarith),
      power_exceeds_constant_eventually 51 0.1 (by norm_num),
      log_times_const_le_power 1 c₀ hc0,
      log_times_const_le_power (2 * |B| + 100 * c₀) c₀ hc0,
      log_times_const_le_power (4 * |B|) 1 one_pos,
      log_times_const_le_power (160 * c₀) 1 one_pos,
      log_times_const_le_power (2 * ((vec_to_int : ℝ) * ((box_theta_transform : ℝ) + 2)) * |B|) 1 one_pos,
      quadratic_log_le_cubic_log (40 * ((2 * A + 7) / Real.log 2) * c₀)
        (2 * ((2 * A + 7) / Real.log 2) * Real.log 2 + 500 * c₀) (24 * Real.log 2),
      polylog_le_linear 1 3] with x hx hxC h_extra_31 lam_ge_hundred hD hcard numeric_bound nonvanishing_log_representation h_log_nonneg_57 integrality_adjoint_kernel_2 h_tendsto_at_top left_kernel_of_one_minus_eps vec_dot_prop pade_approx_main
    have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
    have hx2 : (2 : ℝ) ≤ x := le_trans (by norm_num) hx
    rw [rpow_one] at integrality_adjoint_kernel_2 h_tendsto_at_top left_kernel_of_one_minus_eps
    exact {
      two := hx2
      S_at_least_100_step_instance_bounds := lam_ge_hundred
      card := fun n K hn1 hn _ hK => card_D_le_S A aQ c₀ x d n K hA hx1 hn1 hn hK hcard
      shift_preserves_span_pair := power_bound_via_log A c₀ x hA h_iterate_ge_two hx
      eta_bound_9 := neg_pow_ceil_logb_upper_bound A x hA hx
      power_decay_bound := neg_pow_le_fiftieth A x hA hx
      power_bound_2 := pow_abs_bound_via_c0 aQ c₀ x mat_vec_eq_delta hx1
      sqrt_bound_4 := sqrt_pow_bound_via_c0 aQ c₀ x mat_vec_eq_delta hx1
      approximation_implies_eventually_probabilistic_independence_bounds := mul_pow_le_pow_shift c₀ x D hx1 hD
      log_le_pow := by linarith
      low_rank_decomposition_circuit_complexity_encoding_3 := hxC
      h_growth_bound_3 := linear_combination_pow_bound x hx1 numeric_bound
      pairing_map := pow_add_one_le_pow_nat a x c hx2 analytic_equiv_property_implication
      n0_times_c0_cubed_bound := pow_le_pow_right₀ hx1 (by omega)
      mod := fun n hn1 hn lq hlq => log_polynomial_inequalities A c₀ sub_approximation_closure x lq n hA hc0.le hx1 hn1 hn hlq vec_dot_prop pade_approx_main h_extra_31
      lambda_at_least_100 := fun lie_bracket_eq_x subfield_gen_canonical_le k hk => linear_log_bound_x_squared B c₀ x lie_bracket_eq_x k hx2 subfield_gen_canonical_le hk integrality_adjoint_kernel_2 h_tendsto_at_top
      h_log_bound_141 := fun log_house hlh => linear_log_bound_x_pow_c0 B c₀ x log_house hx1 hlh h_log_nonneg_57
      construct_sieve_object := fun lie_bracket_eq_x log_house h_lattice_le_t subfield_gen_canonical_le hlh h_u_exists k hk =>
        combined_linear_log_bound_x_squared B x lie_bracket_eq_x log_house h_lattice_le_t box_theta_transform vec_to_int k hx2 subfield_gen_canonical_le hlh h_u_exists hk integrality_adjoint_kernel_2 left_kernel_of_one_minus_eps }
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp homogeneous_form_eval_diophantine_approximation_main_2
  exact ⟨x₁, hx₁⟩

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.large_parameter_existence
