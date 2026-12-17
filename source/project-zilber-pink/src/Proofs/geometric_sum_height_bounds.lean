module
public import Proofs.height_bound_framework

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open Finset

private theorem geometric_sum_bound_height_bound_framework_4 (d : ℝ) (hd : 1 ≤ d) (n : ℕ) :
    (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) ≤ (d - 7 / 8) * (8 * d) ^ (n + 1) := by
  induction n with
  | zero => simp; nlinarith
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have hx : 0 ≤ (8 * d) ^ (n + 1) := by positivity
    have house_pow_le_pow_house : (8 * d) ^ (n + 1 + 1) = (8 * d) ^ (n + 1) * (8 * d) := pow_succ _ _
    rw [house_pow_le_pow_house]
    nlinarith

private theorem coeff_bound_via_house (d K κ : ℝ) (hd : 1 ≤ d) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (n : ℕ) :
    d * (K + κ) + (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) * (K + κ + 1) ≤
      (8 * d) ^ (n + 1) * (K + κ + 1) * (d - 3 / 4) := by
  rw [← sum_mul]
  have hg := geometric_sum_bound_height_bound_framework_4 d hd n
  have hE : 0 ≤ K + κ + 1 := by linarith
  have hx : 8 * d ≤ (8 * d) ^ (n + 1) := le_self_pow₀ (by linarith) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right hg hE, mul_le_mul_of_nonneg_right hx hE]

private theorem linear_bound_in_parameters_height_bound_framework_4 (s m κ d q t : ℕ) (hd : 1 ≤ d) (hq : 3 ≤ q) :
    10 * d * (2 * bound_q_m q m + 9 * d * q) ≤ composite_bound_height_bound_framework_4 s m κ d q t := by
  have hr : 1 ≤ q_t_bound q t ^ 4 := Nat.one_le_pow _ _ (by unfold q_t_bound; positivity)
  have hE : 1 ≤ bound_with_kappa q s (s_q_t_bound s q t) m κ := by unfold bound_with_kappa; omega
  have hx : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have hG : d ≤ power_sum_coefficient_sequence d q s (s_q_t_bound s q t) m κ (d + 1) := by
    simp only [power_sum_coefficient_sequence]; nlinarith
  unfold composite_bound_height_bound_framework_4 global_bound_constant
  set X := bound_m_times_base s (s_q_t_bound s q t) m + bound_q_s_l_m q s (s_q_t_bound s q t) m
  set K' := bound_q_m q m
  set G := power_sum_coefficient_sequence d q s (s_q_t_bound s q t) m κ (d + 1)
  set R := q_t_bound q t ^ 4
  have h1 : 2 * K' + 9 * d * q ≤ 10 * q * (K' + X + G) := by nlinarith
  calc 10 * d * (2 * K' + 9 * d * q) ≤ 10 * d * (10 * q * (K' + X + G)) := by gcongr
    _ = 100 * d * q * 1 * (K' + X + G) := by ring
    _ ≤ 100 * d * q * R * (K' + X + G) := by gcongr
    _ = _ := by simp only [X]; ring

private theorem function_value_nonneg_and_bounded (q t : ℕ) (hq : 3 ≤ q) (h o A J : ℝ) (w : move_type (q_t_bound q t) → ℝ)
    (left_kernel_of_one_minus_eps : 0 < J) (hh : 0 < h) (ho : 0 ≤ o) :
    0 ≤ height_bound_max_expression q (q_t_bound q t) (piecewise_weight_function q (q_t_bound q t) h o A J w) ∧
      height_bound_max_expression q (q_t_bound q t) (piecewise_weight_function q (q_t_bound q t) h o A J w) ≤ (h + o) / J := by
  have hr : (0 : ℝ) < q_t_bound q t := by unfold q_t_bound; push_cast; positivity
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [height_bound_max_expression, piecewise_weight_function]
  simp
  refine ⟨?_, ?_⟩
  · exact Or.inl (by positivity)
  have hβ : (q_t_bound q t : ℝ) * ((q * h - A + o) / (q_t_bound q t * J)) = (q * h - A + o) / J := by
    field_simp
  rw [hβ, ← add_div, div_div, div_le_div_iff₀ (by positivity) left_kernel_of_one_minus_eps]
  nlinarith [mul_nonneg (mul_nonneg ho left_kernel_of_one_minus_eps.le) (by linarith : (0 : ℝ) ≤ q - 2)]

theorem main_bound_proposition_general_instance : main_bound_proposition_general := by
  intro d q t s m κ h o A w hd hq hh ho le_mul_of_one _ _ j hj1 h_j_def
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have left_kernel_of_one_minus_eps : 0 < scaling_factor_expression d q m h := by unfold scaling_factor_expression; positivity
  obtain ⟨h_obtained_9, h_submodule_pow_le⟩ := function_value_nonneg_and_bounded q t hq h o A (scaling_factor_expression d q m h) w left_kernel_of_one_minus_eps hh ho
  have hk : 10 * (d : ℝ) * (2 * (bound_q_m q m : ℝ) + 9 * d * q) ≤ (composite_bound_height_bound_framework_4 s m κ d q t : ℝ) := by
    exact_mod_cast linear_bound_in_parameters_height_bound_framework_4 s m κ d q t hd hq
  simp only [weight_function_diophantine_complexity_bounds, power_sum_coefficient_sequence, bound_with_kappa]
  push_cast
  set J := scaling_factor_expression d q m h with def_j_eq
  set χ := height_bound_max_expression q (q_t_bound q t) (piecewise_weight_function q (q_t_bound q t) h o A J w)
  set K := (bound_q_s_l_m q s (s_q_t_bound s q t) m : ℝ)
  set k := (composite_bound_height_bound_framework_4 s m κ d q t : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set G := (8 * (d : ℝ)) ^ (i + 1) * (K + κ + 1)
  have hC := coeff_bound_via_house d K κ hd' hK hκ i
  have valuation_compat_2 : 0 ≤ d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) := by
    have : 0 ≤ ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) :=
      sum_nonneg fun x _ => by positivity
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  refine ⟨mul_nonneg valuation_compat_2 h_obtained_9, ?_⟩
  have hG : 8 ≤ G := by
    have z_sub_x_ne_zero : 8 * (d : ℝ) ≤ (8 * d) ^ (i + 1) := le_self_pow₀ (by linarith) (by omega)
    have : 1 ≤ K + κ + 1 := by linarith
    nlinarith
  have h_left_kernel_5 : J ≤ h * k := by
    rw [def_j_eq, scaling_factor_expression]
    nlinarith [mul_le_mul_of_nonneg_right hk hh.le]
  have transition_matrix_existence : 0 < k := by
    have : 0 < 10 * (d : ℝ) * (2 * (bound_q_m q m : ℝ) + 9 * d * q) := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      positivity
    linarith
  have h_inv_k_le_h_j : 1 / k ≤ h / J := by
    rw [div_le_div_iff₀ transition_matrix_existence left_kernel_of_one_minus_eps]
    linarith
  have hsize : (d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1)) * χ ≤
      G * (d - 3 / 4) * ((h + o) / J) :=
    mul_le_mul hC h_submodule_pow_le h_obtained_9 (by nlinarith)
  have key : G * (d - 3 / 4) * (h + o) + h ≤ G * (d * (h - o)) := by
    nlinarith [mul_le_mul_of_nonneg_left le_mul_of_one (by linarith : (0 : ℝ) ≤ G), mul_nonneg (by linarith : (0 : ℝ) ≤ G) ho,
      mul_nonneg (by linarith : (0 : ℝ) ≤ G - 2) hh.le]
  calc _ ≤ G * (d - 3 / 4) * ((h + o) / J) + h / J := add_le_add hsize h_inv_k_le_h_j
    _ = (G * (d - 3 / 4) * (h + o) + h) / J := by ring
    _ ≤ G * (d * (h - o)) / J := div_le_div_of_nonneg_right key left_kernel_of_one_minus_eps.le
    _ = G * (d * (h - o) / J) := by ring

end bounded_height_framework.height_bound_framework
