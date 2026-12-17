module

public import Proofs.log_power_asymptotics_2

@[expose] public section

noncomputable section

open Filter Real spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.large_parameter_existence.asymptotic_log_power_lemmas

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.large_parameter_existence.log_power_product_bounds

theorem card_D_le_S (A aQ c₀ x : ℝ) (d n K : ℕ) (hA : 0 ≤ A) (hx : 1 ≤ x) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.9 : ℝ)) (hK : (K : ℝ) ≤ x ^ aQ)
    (hC : (2 ^ 23 * 51 * d : ℝ) ≤ x ^ (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)))) :
    ((K * (50 * n + 1) * 2 ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10) * d : ℕ) : ℝ) *
      2 ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10 + 1) ≤ x ^ c₀ := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hG := pow_two_ceil_logb2_add_ten_le_x_pow_P (2 * A + 7) x (by linarith) hx
  set g := ⌈(2 * A + 7) * logb 2 x⌉₊ + 10 with hg
  have hn' : (50 * (n : ℝ) + 1) ≤ 51 * x ^ (0.9 : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have p1 : 0 ≤ x ^ aQ := rpow_nonneg hx0.le _
  have p2 : 0 ≤ x ^ (0.9 : ℝ) := rpow_nonneg hx0.le _
  have two_pow_le_ack_three : 0 ≤ x ^ (2 * A + 7) := rpow_nonneg hx0.le _
  have q_bracket_bound : (0 : ℝ) ≤ 2 ^ g := by positivity
  have s1 : (K : ℝ) * (50 * n + 1) ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) :=
    mul_le_mul hK hn' (by positivity) p1
  have s2 : (K : ℝ) * (50 * n + 1) * 2 ^ g ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) :=
    mul_le_mul s1 hG q_bracket_bound (mul_nonneg p1 (by positivity))
  have main_theorem_chain_2_main_implication_chains : (K : ℝ) * (50 * n + 1) * 2 ^ g * d ≤
      x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d :=
    mul_le_mul_of_nonneg_right s2 (by positivity)
  have main_theorem_chain_3_main_implication_chains : (K : ℝ) * (50 * n + 1) * 2 ^ g * d * (2 * 2 ^ g) ≤
      x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d * (2 * (2 ^ 11 * x ^ (2 * A + 7))) :=
    mul_le_mul main_theorem_chain_2_main_implication_chains (by linarith) (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg p1 (by positivity)) (by positivity)) (by positivity))
  have e : x ^ aQ * x ^ (0.9 : ℝ) * x ^ (2 * A + 7) * x ^ (2 * A + 7) =
      x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := by
    rw [rpow_add hx0 (aQ + 0.9 + (2 * A + 7)), rpow_add hx0 (aQ + 0.9), rpow_add hx0 aQ]
  have perm_cond_apply : 0 ≤ x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := rpow_nonneg hx0.le _
  push_cast
  calc (K : ℝ) * (50 * n + 1) * 2 ^ g * d * 2 ^ (g + 1)
      = (K : ℝ) * (50 * n + 1) * 2 ^ g * d * (2 * 2 ^ g) := by ring
    _ ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d *
        (2 * (2 ^ 11 * x ^ (2 * A + 7))) := main_theorem_chain_3_main_implication_chains
    _ = (2 ^ 23 * 51 * d) * (x ^ aQ * x ^ (0.9 : ℝ) * x ^ (2 * A + 7) * x ^ (2 * A + 7)) := by ring
    _ ≤ x ^ (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7))) *
        x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := by
      rw [e]; exact mul_le_mul_of_nonneg_right hC perm_cond_apply
    _ = x ^ c₀ := by rw [← rpow_add hx0, sub_add_cancel]

theorem log_polynomial_inequalities (A c₀ sub_approximation_closure x lq : ℝ) (n : ℕ) (hA : 0 ≤ A) (hc : 0 ≤ c₀) (hx : 1 ≤ x) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.9 : ℝ)) (hlq : lq ≤ 2 * x ^ 2)
    (vec_dot_prop : 40 * ((2 * A + 7) / log 2) * c₀ * log x ^ 2 +
      (2 * ((2 * A + 7) / log 2) * log 2 + 500 * c₀) * log x + 24 * log 2 ≤ log x ^ 3)
    (pade_approx_main : 1 * log x ^ 3 ≤ x) (h_det_norm_lower_bound : 100 * log (max sub_approximation_closure 4) + 4 ≤ x) :
    lq + (2 * ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
        2 * log (⌈max sub_approximation_closure 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ)) ≤ x ^ 3 ∧
      2 * ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
          2 * log (⌈max sub_approximation_closure 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
        (100 * log (max sub_approximation_closure 4) + 1) * n + log x ^ 3 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 ≤ log x := log_nonneg hx
  have h_matroid_closure_3 : (4 : ℝ) ≤ max sub_approximation_closure 4 := le_max_right _ _
  have w_bound_2 : 0 < log (max sub_approximation_closure 4) := log_pos (by linarith)
  have hS : 1 ≤ x ^ c₀ := one_le_rpow hx hc
  have hy1 : 1 ≤ (x ^ c₀) ^ 20 := one_le_pow₀ hS
  have h_power_ineq_6 : 1 ≤ max sub_approximation_closure 4 ^ (50 * n) := one_le_pow₀ (by linarith)
  have hy2 : 1 ≤ max sub_approximation_closure 4 ^ (50 * n) * (x ^ c₀) ^ 30 :=
    one_le_mul_of_one_le_of_one_le h_power_ineq_6 (one_le_pow₀ hS)
  have analytic_approx : log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) ≤ log 2 + 20 * c₀ * log x := by
    have := ceiling_power_log_bound _ hy1
    rw [Real.log_pow, log_rpow hx0] at this
    push_cast at this
    linarith
  have t_s1_not_in := log_nat_ceil_nonneg _ hy1
  have iterated_tower_bounds_2 : log (⌈max sub_approximation_closure 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
      log 2 + 50 * n * log (max sub_approximation_closure 4) + 30 * c₀ * log x := by
    have := ceiling_power_log_bound _ hy2
    rw [log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, log_rpow hx0] at this
    push_cast at this
    linarith
  have hg := nat_ceil_logb2_add_ten_le_natural_log_form (2 * A + 7) x (by linarith) hx
  set u := (2 * A + 7) / log 2 with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (log_nonneg one_le_two)
  set g : ℝ := ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) with g_def
  have prod : g * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) ≤ (u * log x + 11) * (log 2 + 20 * c₀ * log x) :=
    mul_le_mul hg analytic_approx t_s1_not_in (by positivity)
  have expand : 2 * ((u * log x + 11) * (log 2 + 20 * c₀ * log x)) =
      40 * u * c₀ * log x ^ 2 + (2 * u * log 2 + 440 * c₀) * log x + 22 * log 2 := by ring
  have n1_bound : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsum : 2 * g * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
      2 * log (⌈max sub_approximation_closure 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
      (100 * log (max sub_approximation_closure 4) + 1) * n + log x ^ 3 := by
    nlinarith
  refine ⟨?_, hsum⟩
  have pow_frac_le_self : x ^ (0.9 : ℝ) ≤ x := by
    have := rpow_le_rpow_of_exponent_le hx (show (0.9 : ℝ) ≤ 1 by norm_num)
    rwa [rpow_one] at this
  have hnx : (100 * log (max sub_approximation_closure 4) + 1) * n ≤ (100 * log (max sub_approximation_closure 4) + 1) * x :=
    mul_le_mul_of_nonneg_left (le_trans hn pow_frac_le_self) (by linarith)
  have hx2 : (100 * log (max sub_approximation_closure 4) + 2) * x ≤ (100 * log (max sub_approximation_closure 4) + 2) * x ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hx3 : (100 * log (max sub_approximation_closure 4) + 4) * x ^ 2 ≤ x * x ^ 2 :=
    mul_le_mul_of_nonneg_right h_det_norm_lower_bound (by positivity)
  have eval_rename_sum_inr_eq_aeval_map : x * x ^ 2 = x ^ 3 := by ring
  linarith

theorem linear_log_bound_x_squared (B c₀ x lie_bracket_eq_x : ℝ) (k : ℕ) (hx : 2 ≤ x) (subfield_gen_canonical_le : lie_bracket_eq_x ≤ B * log x) (hk : (k : ℝ) ≤ x + 1)
    (hB : 4 * |B| * log x ≤ x) (hc : 160 * c₀ * log x ≤ x) :
    k * lie_bracket_eq_x + 80 * c₀ * log x ≤ x ^ 2 := by
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have transition_matrix_existence : (0 : ℝ) ≤ k := by positivity
  have h1 : lie_bracket_eq_x ≤ |B| * log x := le_trans subfield_gen_canonical_le (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  have h_alg_indep_basis : 0 ≤ |B| * log x := mul_nonneg (abs_nonneg B) hL
  have h2 : (k : ℝ) * lie_bracket_eq_x ≤ k * (|B| * log x) := mul_le_mul_of_nonneg_left h1 transition_matrix_existence
  have h3 : (k : ℝ) * (|B| * log x) ≤ (x + 1) * (|B| * log x) := mul_le_mul_of_nonneg_right hk h_alg_indep_basis
  have h4 : (x + 1) * (4 * |B| * log x) ≤ (x + 1) * x := mul_le_mul_of_nonneg_left hB (by linarith)
  nlinarith

theorem linear_log_bound_x_pow_c0 (B c₀ x log_house : ℝ) (hx : 1 ≤ x) (hlh : log_house ≤ B * log x)
    (h : (2 * |B| + 100 * c₀) * log x ≤ x ^ c₀) : 2 * log_house + 100 * c₀ * log x ≤ x ^ c₀ := by
  have hL : 0 ≤ log x := log_nonneg hx
  have h1 : log_house ≤ |B| * log x := le_trans hlh (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  nlinarith

theorem combined_linear_log_bound_x_squared (B x lie_bracket_eq_x log_house h_lattice_le_t : ℝ) (box_theta_transform vec_to_int k : ℕ) (hx : 2 ≤ x) (subfield_gen_canonical_le : lie_bracket_eq_x ≤ B * log x)
    (hlh : log_house ≤ B * log x) (h_u_exists : h_lattice_le_t ≤ B * log x) (hk : (k : ℝ) ≤ x + 1)
    (hB : 4 * |B| * log x ≤ x) (left_kernel_of_one_minus_eps : 2 * ((vec_to_int : ℝ) * ((box_theta_transform : ℝ) + 2)) * |B| * log x ≤ x) :
    k * lie_bracket_eq_x + vec_to_int * (log_house + (box_theta_transform + 1) * h_lattice_le_t) ≤ x ^ 2 := by
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have transition_matrix_existence : (0 : ℝ) ≤ k := by positivity
  have j_squared_eq_neg_one : (0 : ℝ) ≤ vec_to_int := by positivity
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ (box_theta_transform : ℝ) + 1 := by positivity
  have h_alg_indep_basis : 0 ≤ |B| * log x := mul_nonneg (abs_nonneg B) hL
  have up : ∀ y : ℝ, y ≤ B * log x → y ≤ |B| * log x := fun y hy =>
    le_trans hy (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  have h2 : (k : ℝ) * lie_bracket_eq_x ≤ k * (|B| * log x) := mul_le_mul_of_nonneg_left (up _ subfield_gen_canonical_le) transition_matrix_existence
  have h3 : (k : ℝ) * (|B| * log x) ≤ (x + 1) * (|B| * log x) := mul_le_mul_of_nonneg_right hk h_alg_indep_basis
  have h4 : (x + 1) * (4 * |B| * log x) ≤ (x + 1) * x := mul_le_mul_of_nonneg_left hB (by linarith)
  have h5 : log_house + (box_theta_transform + 1) * h_lattice_le_t ≤ |B| * log x + (box_theta_transform + 1) * (|B| * log x) :=
    add_le_add (up _ hlh) (mul_le_mul_of_nonneg_left (up _ h_u_exists) h_log_height_nonneg_2)
  have reduction_coordinate_height_dichotomy : (vec_to_int : ℝ) * (log_house + (box_theta_transform + 1) * h_lattice_le_t) ≤ vec_to_int * (|B| * log x + (box_theta_transform + 1) * (|B| * log x)) :=
    mul_le_mul_of_nonneg_left h5 j_squared_eq_neg_one
  nlinarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.large_parameter_existence.log_power_product_bounds
