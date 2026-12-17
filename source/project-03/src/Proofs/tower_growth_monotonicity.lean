import Proofs.uniform_height_composition
import Proofs.bounding_function_properties
import Proofs.lattice_bound_properties

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open bounded_height_framework.E

def auxiliary_parameter_T (N M : ℕ) : ℕ :=
  let F := N.factorial
  let P := ((2 * F) ^ (F + 1)).factorial
  let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)
  let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ diophantine_approximation_height_bounds.sub_fin_succ 4 (N + N + F + 440)) *
      (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
  (N + 1) * (P * (T + 1)) + N + P

namespace growth_bound_monotonicity

theorem sum_bounded_by_card_times_max_growth_bound_monotonicity {f : ℕ → ℕ} {m c : ℕ} (h : ∀ i ≤ m, f i ≤ c) :
    ∑ i ∈ Finset.range (m + 1), f i ≤ (m + 1) * c := by
  have := Finset.sum_le_card_nsmul (Finset.range (m + 1)) f c fun i hi =>
    h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  simpa using this

theorem pow_monotone_two_var {a b m n : ℕ} (hab : a ≤ b) (hmn : m ≤ n) (hb : 0 < b) :
    a ^ m ≤ b ^ n :=
  (Nat.pow_le_pow_left hab m).trans (Nat.pow_le_pow_right hb hmn)

theorem self_pow_positive (N : ℕ) : 0 < N ^ N := by
  rcases N.eq_zero_or_pos with rfl | h
  · simp
  · exact pow_pos h N

theorem self_pow_monotone {N' N : ℕ} (h : N' ≤ N) : N' ^ N' ≤ N ^ N := by
  rcases N'.eq_zero_or_pos with rfl | h'
  · rw [pow_zero]
    exact Nat.succ_le_of_lt (self_pow_positive N)
  · exact pow_monotone_two_var h h (h'.trans_le h)

theorem tower_bound_monotone_growth_bound_monotonicity {n e d n' e' d' : ℕ} (hn : n ≤ n') (he : e ≤ e') (hd : d ≤ d') :
    double_exponential_tower_bound n e d ≤ double_exponential_tower_bound n' e' d' := by
  unfold double_exponential_tower_bound
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (hydra_growth_complexity_bounds.f_h_monotone 4 (by omega)))

theorem double_factorial_bound_monotone {N' N : ℕ} (h : N' ≤ N) : double_factorial_bound_height_and_lattice_definitions N' ≤ double_factorial_bound_height_and_lattice_definitions N := by
  unfold double_factorial_bound_height_and_lattice_definitions power_2d_d_plus_1
  exact Nat.factorial_le (pow_monotone_two_var (Nat.mul_le_mul_left 2 (Nat.factorial_le h))
    (Nat.add_le_add_right (Nat.factorial_le h) 1) (Nat.mul_pos two_pos (Nat.factorial_pos N)))

theorem factorial_power_bound_monotone {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    factorial_power_bound_height_and_lattice_definitions_3 N' M ≤ factorial_power_bound_height_and_lattice_definitions_3 N M := by
  unfold factorial_power_bound_height_and_lattice_definitions_3
  exact Nat.mul_le_mul (Nat.factorial_le h) (pow_monotone_two_var
    (Nat.mul_le_mul (self_pow_monotone h) (Nat.pow_le_pow_right (Nat.succ_pos M) h)) h
    (Nat.mul_pos (self_pow_positive N) (pow_pos (Nat.succ_pos M) N)))

theorem composed_bound_monotone {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    composed_bound_nm N' M ≤ composed_bound_nm N M := by
  unfold composed_bound_nm mixed_polynomial_bound
  have hL := double_factorial_bound_monotone h
  have l_pos : 0 < 2 * double_factorial_bound_height_and_lattice_definitions N := Nat.mul_pos two_pos (Nat.factorial_pos _)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h 2)
    (Nat.pow_le_pow_right (Nat.succ_pos M) hL))
    (pow_monotone_two_var (Nat.mul_le_mul_left 2 hL) h l_pos)) (factorial_power_bound_monotone M h)

theorem bound_op_a_in_N {N' N : ℕ} (h : N' ≤ N) :
    double_sum_over_range double_exponential_tower_bound N' ≤ (N + 1) * ((N.factorial + 1) * double_exponential_tower_bound N N N.factorial) := by
  unfold double_sum_over_range
  have hF := Nat.factorial_le h
  calc ∑ n ∈ Finset.range (N' + 1), ∑ d ∈ Finset.range (N'.factorial + 1), double_exponential_tower_bound n N' d
      ≤ (N' + 1) * ((N'.factorial + 1) * double_exponential_tower_bound N N N.factorial) :=
        sum_bounded_by_card_times_max_growth_bound_monotonicity fun n hn => sum_bounded_by_card_times_max_growth_bound_monotonicity fun d hd =>
          tower_bound_monotone_growth_bound_monotonicity (hn.trans h) h (hd.trans hF)
    _ ≤ (N + 1) * ((N.factorial + 1) * double_exponential_tower_bound N N N.factorial) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem bound_op_b_in_N {N' N : ℕ} (h : N' ≤ N) :
    double_sum_two_index two_times_cube N' ≤ (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) := by
  unfold double_sum_two_index
  have hF := Nat.factorial_le h
  calc ∑ n ∈ Finset.range (N' + 1), ∑ d ∈ Finset.range (N'.factorial + 1), two_times_cube n d
      ≤ (N' + 1) * ((N'.factorial + 1) * (2 * N.factorial ^ 3)) :=
        sum_bounded_by_card_times_max_growth_bound_monotonicity fun n _ => sum_bounded_by_card_times_max_growth_bound_monotonicity fun d hd =>
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hd.trans hF) 3)
    _ ≤ (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem composite_bound_le_explicit_polynomial_factorial_expression {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    composite_bound_abc double_exponential_tower_bound two_times_cube N' M ≤
      (N + 1) * ((N.factorial + 1) * double_exponential_tower_bound N N N.factorial) *
        (1 + double_factorial_bound_height_and_lattice_definitions N * (M + 1) + N * composed_bound_nm N M +
          (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) * (M + 2)) +
        composed_bound_nm N M + 1 := by
  unfold composite_bound_abc
  have h1 := bound_op_a_in_N h
  have h2 := bound_op_b_in_N h
  have h3 := double_factorial_bound_monotone h
  have h4 := composed_bound_monotone M h
  gcongr

theorem final_bound_le_auxiliary_parameter (N M : ℕ) :
    final_bound_acn double_exponential_tower_bound two_times_cube N M ≤ auxiliary_parameter_T N M := by
  have hs : cumulative_bound_sum double_exponential_tower_bound two_times_cube N M ≤
      (N + 1) * (double_factorial_bound_height_and_lattice_definitions N * ((N + 1) * ((N.factorial + 1) * double_exponential_tower_bound N N N.factorial) *
        (1 + double_factorial_bound_height_and_lattice_definitions N * (M + 1) + N * composed_bound_nm N M +
          (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) * (M + 2)) +
        composed_bound_nm N M + 1 + 1)) + N := by
    unfold cumulative_bound_sum
    exact Nat.add_le_add_right (sum_bounded_by_card_times_max_growth_bound_monotonicity fun N' hN' =>
      Nat.mul_le_mul (double_factorial_bound_monotone hN') (Nat.add_le_add_right (composite_bound_le_explicit_polynomial_factorial_expression M hN') 1)) N
  unfold final_bound_acn
  exact Nat.add_le_add_right hs _

end growth_bound_monotonicity

theorem bounded_hitting_time_holds_for_auxiliary_T : bounded_hitting_time auxiliary_parameter_T := fun N M c u0 hc hu hz => by
  obtain ⟨k, hk, h⟩ := property_of_A_C_height_and_lattice_definitions_3 double_exponential_tower_bound two_times_cube vanishing_bound_uniform_instance relation_property_instance
    N M c u0 hc hu hz
  exact ⟨k, hk.trans (growth_bound_monotonicity.final_bound_le_auxiliary_parameter N M), h⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
