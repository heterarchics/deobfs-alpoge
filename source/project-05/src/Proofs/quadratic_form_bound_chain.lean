import Proofs.ramsey_density_complexity
import Proofs.size_degree_exponential_bounds

namespace bounded_height_framework.tower_data_probabilistic_independence_bounds
open E height_bound_monomial_system E.hydra_growth_complexity_bounds

theorem bound_on_at_2000 (n : ℕ) : expanded_bound 2000 n ≤ 2 ^ (12 * n + 48) := by
  have hP : n < 2 ^ n := Nat.lt_two_pow_self
  have hQ : 1755 ^ n ≤ 2 ^ (11 * n) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
  have hPQ : 2 ^ n ≤ 2 ^ (11 * n) := Nat.pow_le_pow_right two_pos (by omega)
  have hP1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have e : 2 ^ (12 * n + 48) = 2 ^ 48 * (2 ^ n * 2 ^ (11 * n)) := by ring
  have hm : max (max n 10) 2000 ≤ n + 2000 := by omega
  have hB : exponent_bound_approximation_framework 2000 n ≤ 2023 * 2 ^ (11 * n) := by unfold exponent_bound_approximation_framework threshold_max_approximation_framework; omega
  have hC : composite_bound_approximation_framework 2000 n ≤ exponent_bound_approximation_framework 2000 n * power_of_two_bound_approximation_framework n + (100 * n + 610) := by unfold composite_bound_approximation_framework; omega
  unfold expanded_bound
  rw [e]
  have hc : power_of_two_bound_approximation_framework n = 1729 * 2 ^ n := rfl
  rw [hc] at hC ⊢
  generalize exponent_bound_approximation_framework 2000 n = B at *
  generalize 2 ^ n = P at *
  generalize 2 ^ (11 * n) = Q at *
  nlinarith

variable {y : ℕ} (hy : 20 ≤ y)
include hy

theorem from_linear_bound {a : ℕ} (ha : a ≤ 2 ^ y) : equiv_structure 0 y 6 (200 * expanded_bound 2000 a ^ 2) := by
  have h1 : 200 * expanded_bound 2000 a ^ 2 ≤ 2 ^ (24 * a + 104) := by
    calc 200 * expanded_bound 2000 a ^ 2 ≤ 2 ^ 8 * (2 ^ (12 * a + 48)) ^ 2 := 
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (bound_on_at_2000 a) 2)
      _ = 2 ^ (24 * a + 104) := by ring
  have h_pow_le_pow_6 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
  have e : 2 ^ (y + 6) = 64 * 2 ^ y := by ring
  have h2 : 24 * a + 104 ≤ 2 ^ (y + 6) := by omega
  exact h1.trans (Nat.pow_le_pow_right two_pos h2)

theorem from_quadratic_bound {a : ℕ} (ha : a ^ 2 ≤ 2 ^ y) : equiv_structure 0 y 3 (3 ^ (a ^ 2 + a + 8)) := by
  have h1 : 3 ^ (a ^ 2 + a + 8) ≤ 2 ^ (2 * (a ^ 2 + a + 8)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have h_pow_le_pow_6 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
  have e : 2 ^ (y + 3) = 8 * 2 ^ y := by ring
  have h_idempotent_4 : a ≤ a ^ 2 := by nlinarith
  have h2 : 2 * (a ^ 2 + a + 8) ≤ 2 ^ (y + 3) := by omega
  exact h1.trans (Nat.pow_le_pow_right two_pos h2)

theorem composed_with {a k : ℕ} (ha : a ^ 2 ≤ 2 ^ y) (hk : equiv_structure 1 y 0 k) :
    equiv_structure 1 y 6 (tower_exponent_fn a k) := by
  have n := @tower_bound_large_y 1 y hy
  unfold tower_exponent_fn
  exact ((((n 2).mul hk).add (n 2)).pow_step (from_quadratic_bound hy ha)).mono (c' := 6) (by decide)

theorem composite_step {a K : ℕ} (ha : a ≤ 2 ^ y) (hK : equiv_structure 1 y 0 K) : equiv_structure 1 y 80 (pair_correlation_complexity.comparison_constant_equals_reference (a ^ 2) a K) := by
  have n₀ := @tower_bound_large_y 0 y hy
  have n := @tower_bound_large_y 1 y hy
  have A : equiv_structure 0 y 0 a := tower_bound_of_single_exp ha
  have b₀ := A.pow 2
  have b := b₀.up
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).pow_step b₀)).mul hK).add (n 1)))).mono (c' := 20) (by decide)
  have Ab := (((n 4).mul A.up).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).pow_step ((n₀ 25).add b₀)).mul (E.pow_step (b₀.add (n₀ 2)))).pow_step ((n₀ 8).mul (A.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul A.up).mul H).mul b).mul (E.pow 3)).mul (Ab.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul A.up).mul (E.pow 3)).mul Ab).mul (Y.pow_step ((n₀ 2).mul b₀))).add (n 100)).mono
    (by decide)

theorem via_ramsey_complexity_bounds_3 {a m : ℕ} (ha : a ≤ 2 ^ y) (hm : equiv_structure 1 y 0 m) : equiv_structure 1 y 8 (scale_params.def_Q_bound a m) := by
  have n := @tower_bound_large_y 1 y hy
  unfold scale_params.def_Q_bound
  exact (((n 100).mul (hm.pow 3)).pow_step (from_linear_bound hy ha)).mono (c' := 8) (by decide)

theorem via_ramsey_complexity_bounds_4 {a k : ℕ} (ha : a ≤ 2 ^ y) (hk : equiv_structure 1 y 0 k) : equiv_structure 1 y 96 (scale_params.auxiliary_bound_definition a k) := by
  have n := @tower_bound_large_y 1 y hy
  have K := ((n 20).mul (hk.pow 4)).mono (c' := 6) (by decide)
  have D := (composite_step (le_add_right hy) (ha.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right y 6)))
    K.shift_y).shift_y_back
  have m := (((n 2).mul hk).mul D).mono (c' := 88) (by decide)
  have P := (via_ramsey_complexity_bounds_3 (le_add_right hy) (ha.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right y 88)))
    m.shift_y).shift_y_back
  unfold scale_params.auxiliary_bound_definition
  exact P.mono (by decide)

theorem via_of {a k : ℕ} (ha : a ^ 2 ≤ 2 ^ y) (hk : equiv_structure 1 y 0 k) :
    equiv_structure 1 y 106 (bounding_function_f scale_params.auxiliary_bound_definition a k) := by
  have n := @tower_bound_large_y 1 y hy
  have T := composed_with hy ha hk
  have h5 : 5 * a ^ 2 ≤ 2 ^ (y + 6) := by
    have e : 2 ^ (y + 6) = 64 * 2 ^ y := by ring
    omega
  have M := (via_ramsey_complexity_bounds_4 (le_add_right hy) h5 T.shift_y).shift_y_back
  unfold bounding_function_f
  exact ((M.add (n 1)).mul T).mono (by decide)

theorem scaled_parameters {a k : ℕ} (ha : a ^ 4 ≤ 2 ^ y) (hk : equiv_structure 1 y 0 k) : equiv_structure 1 y 122 (base_5ary_function a k) := by
  have n := @tower_bound_large_y 1 y hy
  have K := ((n 1000).mul (hk.pow 8)).mono (c' := 10) (by decide)
  have reduction_coordinate_height_dichotomy : (6 * a ^ 2) ^ 2 ≤ 2 ^ (y + 10) := by
    have e : (6 * a ^ 2) ^ 2 = 36 * (a ^ 2 * a ^ 2) := by ring
    have bounded_rational_projection_from_linear_map : a ^ 4 = a ^ 2 * a ^ 2 := by ring
    have h_pow_le_pow_6 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
    have e' : 2 ^ (y + 10) = 1024 * 2 ^ y := by ring
    rw [e, e']
    rw [bounded_rational_projection_from_linear_map] at ha
    linarith
  have L := (via_of (le_add_right hy) reduction_coordinate_height_dichotomy K.shift_y).shift_y_back
  have A := ((n (10 ^ 4)).mul (hk.pow 8)).mono (c' := 10) (by decide)
  have B := ((A.mul (L.add (n 1))).pow 2).mono (c' := 122) (by decide)
  exact B

omit hy in
theorem free_implies_next_level (h : size_and_degree_bounds) : hydra_growth_complexity_bounds := by
  intro d t
  obtain ⟨-, hs, -, morphism_evaluation_at_points⟩ := h d t
  obtain ⟨y, eval_mv_poly_map⟩ : ∃ y, y = 4 * s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t + 32 := ⟨_, rfl⟩
  have el : s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t = 8800 * (2 ^ d * (t + 2)) := by rw [s_eq_lam, witt_approximation_core.final_param_eq_54]; ring
  have scaled_lambda : rank_bound_height_bound_monomial_system d t = 88 * (2 ^ d * (t + 2)) := by rw [rank_bound_height_bound_monomial_system]; ring
  have hP : 2 ^ d ≤ 2 ^ d * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdP : d < 2 ^ d := Nat.lt_two_pow_self
  have hy : 20 ≤ y := by omega
  have hensel_lift_result : 2 ^ (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t + 11) ≤ 2 ^ y := Nat.pow_le_pow_right two_pos (by omega)
  have hll : s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t < 2 ^ (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t + 11) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have h_matroid_closure : degree_threshold_bound d t ^ 4 ≤ 2 ^ y := by
    calc degree_threshold_bound d t ^ 4 ≤ (2 ^ (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t + 8)) ^ 4 := Nat.pow_le_pow_left hs 4
      _ = 2 ^ (4 * s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t + 32) := by ring
      _ = 2 ^ y := by rw [eval_mv_poly_map]
  have z_sub_x_ne_zero : 8 * degree_threshold_bound d t ≤ 2 ^ y := by
    have e : 2 ^ (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t + 11) = 8 * 2 ^ (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t + 8) := by ring
    omega
  have Z : equiv_structure 1 y 0 (size d t) :=
    morphism_evaluation_at_points.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos z_sub_x_ne_zero))
  have B := scaled_parameters hy h_matroid_closure Z
  have R : equiv_structure 0 y 0 (rank_bound_height_bound_monomial_system d t) := tower_bound_of_single_exp (by rw [Nat.add_zero]; omega)
  have D : equiv_structure 0 y 0 d := tower_bound_of_single_exp (by rw [Nat.add_zero]; omega)
  have n₀ := @tower_bound_large_y 0 y hy
  have one := @tower_bound_large_y 1 y hy 1
  have C : equiv_structure 0 y 20 (rank_bound_height_bound_monomial_system d t * F.extended_degree_bound d (rank_bound_height_bound_monomial_system d t)) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono
      (by decide)
  have X : helper_fn_d_n d t + 1 ≤ diophantine_approximation_height_bounds.sub_fin_succ 3 (y + 132) :=
    ((((C.up.add B).add ((B.add one).mul Z)).add one).add one).mono (c' := 132) (by decide)
  have bounded_height_and_index_main_implication : 10 ^ 5 * 2 ^ d * (t + 2) = 100000 * (2 ^ d * (t + 2)) := by ring
  calc helper_fn_d_n d t < helper_fn_d_n d t + 1 := Nat.lt_succ_self _
    _ ≤ diophantine_approximation_height_bounds.sub_fin_succ 3 (y + 132) := X
    _ ≤ diophantine_approximation_height_bounds.sub_fin_succ 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1) := tower_function_monotone_in_second_arg 3 (by rw [bounded_height_and_index_main_implication]; omega)

end bounded_height_framework.tower_data_probabilistic_independence_bounds
