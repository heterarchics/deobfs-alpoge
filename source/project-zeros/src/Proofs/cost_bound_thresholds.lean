module
public import Proofs.sieve_certificate
public import Proofs.zmod_sieve_equidistribution
public import Proofs.predicate_height_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.Base.threshold_cost_bounds

open additive_combinatorics_sieve spectral_character_approximation

def base_threshold_constant (C₀ : ℝ) : ℕ := 4 * ⌈C₀⌉₊ + 20

def cost_bound_expr (C₀ residue_norm_map : ℝ) : ℝ := |residue_norm_map| + 4 * C₀ + 19

def sqrt_plus_linear (C₀ C : ℝ) : ℝ := Real.sqrt (2 * C₀ + 10) + 2 * C

def scaled_product_bound_threshold_cost_bounds (C₀ C ϑ B : ℝ) : ℝ := 10 * (sqrt_plus_linear C₀ C + C + 1) * (|B| / ϑ + 1)

def cost_times_bound_plus_sqrt_sq (C₀ C residue_norm_map : ℝ) : ℝ := C * cost_bound_expr C₀ residue_norm_map + 1 + sqrt_plus_linear C₀ C ^ 2

def scaled_natural_bound (C₀ : ℝ) (K : ℕ) : ℕ := 100 * (2 * K + base_threshold_constant C₀ + 5)

def max_three_bound (C₀ C ϑ B : ℝ) : ℝ := max 3 (max (2 * C) (4 * scaled_product_bound_threshold_cost_bounds C₀ C ϑ B ^ 2))

def large_threshold_threshold_cost_bounds (C₀ C residue_norm_map ϑ B : ℝ) : ℝ :=
  max (10 ^ 9) (max ((C + 1) ^ (40 / 7 : ℝ)) (max (max_three_bound C₀ C ϑ B ^ (1 / ϑ)) (4 * C * cost_bound_expr C₀ residue_norm_map * 10 ^ 9)))

theorem scaled_bound_lower_bounds (C₀ : ℝ) (K : ℕ) : 2500 ≤ scaled_natural_bound C₀ K ∧ 2 * K + 2 + base_threshold_constant C₀ ≤ scaled_natural_bound C₀ K := by
  unfold scaled_natural_bound base_threshold_constant; constructor <;> omega

theorem cost_expr_positivity {C₀ C residue_norm_map : ℝ} (hC₀ : 0 < C₀) (hC : 0 < C) : 0 < cost_times_bound_plus_sqrt_sq C₀ C residue_norm_map := by
  have h3 : 0 < cost_bound_expr C₀ residue_norm_map := by unfold cost_bound_expr; have := abs_nonneg residue_norm_map; linarith
  have := mul_pos hC h3
  unfold cost_times_bound_plus_sqrt_sq; nlinarith [sq_nonneg (sqrt_plus_linear C₀ C)]

structure main_hypothesis_bundle_threshold_cost_bounds (C₀ C residue_norm_map ϑ B : ℝ) (K ce : ℕ) (x : ℝ) (sc : sieve_parameter_context) (h ε Θ : ℝ) (n κ triangular_number_shifted N : ℕ) : Prop where
  hC₀ : 0 < C₀
  hC : 0 < C
  h_threshold_pos : 0 < ϑ
  h_lower_bound_11 : 10 ^ 9 ≤ x
  hxC : C + 1 ≤ x ^ (7 / 40 : ℝ)
  hxK : 4 * C * cost_bound_expr C₀ residue_norm_map * 10 ^ 9 ≤ x
  hn3 : 3 ≤ (n : ℝ)
  cost_bound_scaled : 2 * C ≤ n
  scaled_bound_lower : 4 * scaled_product_bound_threshold_cost_bounds C₀ C ϑ B ^ 2 ≤ n
  hS : sieve_bootstrap_existence.sieve_certificate_structure ce (scaled_natural_bound C₀ K) B x sc h
  hε : ε = (n : ℝ) ^ (-(2 * C₀ + 8))
  hκ : κ = ⌈ε⁻¹ ^ 2⌉₊
  hxn : x ^ ϑ ≤ n
  hnx : (n : ℝ) ≤ x ^ (0.95 : ℝ)
  h_x_le_theta : x ≤ Θ
  h_scaled_bound_le_threshold : Θ ^ scaled_natural_bound C₀ K ≤ sc.T
  term_cyqaoq : Real.log triangular_number_shifted ≤ residue_norm_map * n * Real.log n
  hN1 : 1 ≤ N
  hN2 : Θ ^ (2 * K) ≤ N
  h_scaled_bound_8 : (N : ℝ) ≤ Θ ^ (2 * K + 1)

theorem assemble_main_hypotheses {C₀ C residue_norm_map ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : sieve_parameter_context} {h ε Θ : ℝ} {n κ triangular_number_shifted N : ℕ}
    (hC₀ : 0 < C₀) (hC : 0 < C) (h_threshold_pos : 0 < ϑ) (hx : large_threshold_threshold_cost_bounds C₀ C residue_norm_map ϑ B ≤ x)
    (hS : sieve_bootstrap_existence.sieve_certificate_structure ce (scaled_natural_bound C₀ K) B x sc h) (hε : ε = (n : ℝ) ^ (-(2 * C₀ + 8)))
    (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊) (hxn : x ^ ϑ ≤ n) (hnx : (n : ℝ) ≤ x ^ (0.95 : ℝ)) (h_x_le_theta : x ≤ Θ)
    (h_scaled_bound_le_threshold : Θ ^ scaled_natural_bound C₀ K ≤ sc.T) (term_cyqaoq : Real.log triangular_number_shifted ≤ residue_norm_map * n * Real.log n) (hN1 : 1 ≤ N)
    (hN2 : Θ ^ (2 * K) ≤ N) (h_scaled_bound_8 : (N : ℝ) ≤ Θ ^ (2 * K + 1)) :
    main_hypothesis_bundle_threshold_cost_bounds C₀ C residue_norm_map ϑ B K ce x sc h ε Θ n κ triangular_number_shifted N := by
  have h_sub_ne_zero : (10 : ℝ) ^ 9 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (C + 1) ^ (40 / 7 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : max_three_bound C₀ C ϑ B ^ (1 / ϑ) ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have h_x_le_shift : 4 * C * cost_bound_expr C₀ residue_norm_map * 10 ^ 9 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have nonneg_product_13 : 0 ≤ max_three_bound C₀ C ϑ B := le_trans (by norm_num) (le_max_left _ _)
  have h_exp_bound_12 : max_three_bound C₀ C ϑ B ≤ n := by
    have h1 : (max_three_bound C₀ C ϑ B ^ (1 / ϑ)) ^ ϑ ≤ x ^ ϑ :=
      Real.rpow_le_rpow (Real.rpow_nonneg nonneg_product_13 _) hx3 h_threshold_pos.le
    rw [← Real.rpow_mul nonneg_product_13, one_div, inv_mul_cancel₀ h_threshold_pos.ne', Real.rpow_one] at h1
    exact h1.trans hxn
  have spectrum_map_comp : 0 ≤ C + 1 := by linarith
  have hxC : C + 1 ≤ x ^ (7 / 40 : ℝ) := by
    have h1 : ((C + 1) ^ (40 / 7 : ℝ)) ^ (7 / 40 : ℝ) ≤ x ^ (7 / 40 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg spectrum_map_comp _) hx2 (by norm_num)
    rwa [← Real.rpow_mul spectrum_map_comp, show (40 / 7 : ℝ) * (7 / 40) = 1 by norm_num, Real.rpow_one] at h1
  exact ⟨hC₀, hC, h_threshold_pos, h_sub_ne_zero, hxC, h_x_le_shift, le_trans (le_max_left _ _) h_exp_bound_12,
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h_exp_bound_12,
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h_exp_bound_12, hS, hε, hκ, hxn, hnx, h_x_le_theta, h_scaled_bound_le_threshold,
    term_cyqaoq, hN1, hN2, h_scaled_bound_8⟩

namespace main_hypothesis_bundle_threshold_cost_bounds

variable {C₀ C residue_norm_map ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : sieve_parameter_context} {h ε Θ : ℝ} {n κ triangular_number_shifted N : ℕ}
  (H : main_hypothesis_bundle_threshold_cost_bounds C₀ C residue_norm_map ϑ B K ce x sc h ε Θ n κ triangular_number_shifted N)
include H

theorem x_at_least_one : 1 ≤ x := le_trans (by norm_num) H.h_lower_bound_11

theorem x_leq_sc_T : x ≤ sc.T :=
  (le_self_pow₀ H.x_at_least_one (by have := (scaled_bound_lower_bounds C₀ K).1; omega)).trans H.hS.sc_T_lower_bound

theorem sc_T_at_least_one_billion : 10 ^ 9 ≤ sc.T := H.h_lower_bound_11.trans H.x_leq_sc_T

theorem sc_T_at_least_one : 1 ≤ sc.T := le_trans (by norm_num) H.sc_T_at_least_one_billion

theorem Theta_at_least_one : 1 ≤ Θ := H.x_at_least_one.trans H.h_x_le_theta

theorem h_at_least_one : 1 ≤ h := (one_le_pow₀ H.sc_T_at_least_one).trans H.hS.t_pow_le_h

theorem n_positive : (0 : ℝ) < n := by linarith [H.hn3]

theorem n_at_least_one : (1 : ℝ) ≤ n := by linarith [H.hn3]

theorem n_le_x : (n : ℝ) ≤ x := by
  have := Real.rpow_le_rpow_of_exponent_le H.x_at_least_one (show (0.95 : ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at this
  exact H.hnx.trans this

theorem log_n_at_least_one : 1 ≤ Real.log n := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, H.hn3])

theorem log_n_le_n : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos H.n_positive]

theorem N_at_least_one_scaled_T_parameter_bounds : (1 : ℝ) ≤ N := by exact_mod_cast H.hN1

theorem sc9_nonneg : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := Real.rpow_nonneg (by linarith [H.sc_T_at_least_one]) _

theorem sc9_le_one : zmod_equidistribution_main.sieve_decay_power sc 9 ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos H.sc_T_at_least_one (by norm_num)

theorem log_T_bound : Real.log sc.T ≤ |B| / ϑ * Real.log n := by
  have hS := H.hS
  have hT := H.sc_T_at_least_one
  have kernel_nonzero_2 : sc.ω.S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty sc.ω.S with he | kernel_nonzero_2
    · have h1 := sc.ω.gaussian_sum_one_dim_bound
      rw [he, Finset.sum_empty] at h1
      norm_num at h1
    · exact kernel_nonzero_2
  obtain ⟨P, hP⟩ := kernel_nonzero_2
  have h_lo_bounded : sc.lo ≤ sc.Y := (sc.scaled_component_has P hP).1.trans (sc.scaled_component_has P hP).2
  have h_mem_t : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le H.h_at_least_one hT
  have h2 : Real.log ((h * sc.T) ^ scaled_natural_bound C₀ K) ≤ Real.log sc.Y :=
    Real.log_le_log (by positivity) (hS.lower_endpoint_bound.trans h_lo_bounded)
  rw [Real.log_pow] at h2
  have h3 : Real.log sc.T ≤ Real.log (h * sc.T) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) H.h_at_least_one)
  have hc : (1 : ℝ) ≤ scaled_natural_bound C₀ K := by
    have := (scaled_bound_lower_bounds C₀ K).1
    exact_mod_cast (show 1 ≤ scaled_natural_bound C₀ K by omega)
  have h_g3_fixed : Real.log (h * sc.T) ≤ scaled_natural_bound C₀ K * Real.log (h * sc.T) :=
    le_mul_of_one_le_left (Real.log_nonneg h_mem_t) hc
  have h4 : Real.log sc.T ≤ B * Real.log x := by linarith [hS.log_y_bound_4]
  have hx0 : 0 ≤ Real.log x := Real.log_nonneg H.x_at_least_one
  have h5 : ϑ * Real.log x ≤ Real.log n := by
    have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith [H.x_at_least_one]) ϑ) H.hxn
    rwa [Real.log_rpow (by linarith [H.x_at_least_one])] at this
  have reduction_coordinate_height_dichotomy : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) hx0
  have h_threshold_pos := H.h_threshold_pos
  have h7 : |B| * Real.log x ≤ |B| / ϑ * Real.log n :=
    calc |B| * Real.log x = |B| / ϑ * (ϑ * Real.log x) := by field_simp
      _ ≤ |B| / ϑ * Real.log n := mul_le_mul_of_nonneg_left h5 (div_nonneg (abs_nonneg B) h_threshold_pos.le)
  linarith

theorem epsilon_positive : 0 < ε := by rw [H.hε]; exact Real.rpow_pos_of_pos H.n_positive _

theorem card_inv_le_one : ε ≤ 1 := by
  rw [H.hε]; exact Real.rpow_le_one_of_one_le_of_nonpos H.n_at_least_one (by linarith [H.hC₀])

theorem epsilon_inv_at_least_one : 1 ≤ ε⁻¹ := (one_le_inv₀ H.epsilon_positive).mpr H.card_inv_le_one

theorem n_pow_neg_C0_positive : 0 < (n : ℝ) ^ (-C₀) := Real.rpow_pos_of_pos H.n_positive _

theorem n_pow_neg_C0_le_one : (n : ℝ) ^ (-C₀) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos H.n_at_least_one (by linarith [H.hC₀])

theorem inv_n_pow_neg_C0_le_n_pow_ceil_C0 : ((n : ℝ) ^ (-C₀))⁻¹ ≤ (n : ℝ) ^ ⌈C₀⌉₊ := by
  rw [Real.rpow_neg H.n_positive.le, inv_inv, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le H.n_at_least_one (Nat.le_ceil C₀)

theorem epsilon_squared_formula : ε = ((n : ℝ) ^ (-C₀) / (n : ℝ) ^ 4) ^ 2 := by
  have hn := H.n_positive
  have e1 : ((n : ℝ) ^ (-C₀)) ^ 2 = (n : ℝ) ^ (-C₀ * 2) := by
    rw [Real.rpow_mul hn.le, Real.rpow_two]
  have e2 : ((n : ℝ) ^ 4) ^ 2 = (n : ℝ) ^ (8 : ℝ) := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [H.hε, div_pow, e1, e2, ← Real.rpow_sub hn]
  congr 1; ring

theorem log_epsilon_inverse : Real.log ε⁻¹ = (2 * C₀ + 8) * Real.log n := by
  rw [Real.log_inv, H.hε, Real.log_rpow H.n_positive]; ring

theorem epsilon_inverse_squared_le_kappa : ε⁻¹ ^ 2 ≤ κ := by rw [H.hκ]; exact Nat.le_ceil _

theorem kappa_at_least_one_scaled_T_parameter_bounds : (1 : ℝ) ≤ κ := (one_le_pow₀ H.epsilon_inv_at_least_one).trans H.epsilon_inverse_squared_le_kappa

theorem kappa_le_two_epsilon_inverse_squared : (κ : ℝ) ≤ 2 * ε⁻¹ ^ 2 := by
  have h1 : (κ : ℝ) < ε⁻¹ ^ 2 + 1 := by
    rw [H.hκ]; exact Nat.ceil_lt_add_one (by have := H.epsilon_inv_at_least_one; positivity)
  have h2 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ H.epsilon_inv_at_least_one
  linarith

theorem epsilon_inverse_squared_times_n4_bound : ε⁻¹ ^ 2 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ base_threshold_constant C₀ := by
  have hr := H.n_pow_neg_C0_positive
  have quadratic_form_real_part_nonnegativity : (n : ℝ) ≠ 0 := H.n_positive.ne'
  have e : ∀ ρ : ℝ, ρ ≠ 0 → (((ρ / (n : ℝ) ^ 4) ^ 2)⁻¹) ^ 2 * (n : ℝ) ^ 4 = (n : ℝ) ^ 20 * ρ⁻¹ ^ 4 := by
    intro ρ hρ; field_simp
  have hri : 0 ≤ ((n : ℝ) ^ (-C₀))⁻¹ := inv_nonneg.mpr hr.le
  calc ε⁻¹ ^ 2 * (n : ℝ) ^ 4 = (n : ℝ) ^ 20 * ((n : ℝ) ^ (-C₀))⁻¹ ^ 4 := by rw [H.epsilon_squared_formula, e _ hr.ne']
    _ ≤ (n : ℝ) ^ 20 * ((n : ℝ) ^ ⌈C₀⌉₊) ^ 4 := by
      gcongr
      exact H.inv_n_pow_neg_C0_le_n_pow_ceil_C0
    _ = (n : ℝ) ^ base_threshold_constant C₀ := by rw [base_threshold_constant, ← pow_mul]; ring

theorem log_kappa_n_bound : Real.log ((κ : ℝ) * n) ≤ (4 * C₀ + 18) * Real.log n := by
  have from_membership := H.kappa_at_least_one_scaled_T_parameter_bounds
  have he0 : ε⁻¹ ≠ 0 := inv_ne_zero H.epsilon_positive.ne'
  have h1 : Real.log ((κ : ℝ) * n) ≤ Real.log (2 * ε⁻¹ ^ 2 * n) :=
    Real.log_le_log (mul_pos (by linarith) H.n_positive) (mul_le_mul_of_nonneg_right H.kappa_le_two_epsilon_inverse_squared H.n_positive.le)
  have e1 : Real.log (2 * ε⁻¹ ^ 2 * n) = Real.log 2 + 2 * Real.log ε⁻¹ + Real.log n := by
    rw [Real.log_mul (mul_ne_zero two_ne_zero (pow_ne_zero 2 he0)) H.n_positive.ne',
      Real.log_mul two_ne_zero (pow_ne_zero 2 he0), Real.log_pow]
    push_cast; ring
  have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith [H.hn3])
  rw [e1, H.log_epsilon_inverse] at h1
  nlinarith

theorem combined_log_linear_bound : Real.log triangular_number_shifted + n + Real.log ((κ : ℝ) * n) ≤ cost_bound_expr C₀ residue_norm_map * n * Real.log n := by
  have h1 := H.log_kappa_n_bound
  have hl := H.log_n_at_least_one
  have hn := H.n_at_least_one
  have term_cyqaoq : Real.log triangular_number_shifted ≤ |residue_norm_map| * n * Real.log n :=
    H.term_cyqaoq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self residue_norm_map) H.n_positive.le)
      (by linarith))
  have a1 : (n : ℝ) ≤ n * Real.log n := by nlinarith
  have a2 : Real.log n ≤ n * Real.log n := by nlinarith
  have a3 : (4 * C₀ + 18) * Real.log n ≤ (4 * C₀ + 18) * (n * Real.log n) :=
    mul_le_mul_of_nonneg_left a2 (by linarith [H.hC₀])
  have e : cost_bound_expr C₀ residue_norm_map * n * Real.log n =
      |residue_norm_map| * n * Real.log n + n * Real.log n + (4 * C₀ + 18) * (n * Real.log n) := by
    unfold cost_bound_expr; ring
  rw [e]; linarith

end main_hypothesis_bundle_threshold_cost_bounds

end spectral_character_approximation.Base.threshold_cost_bounds
