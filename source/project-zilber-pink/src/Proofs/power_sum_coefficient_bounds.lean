module
public import Proofs.height_bound_framework

@[expose] public section

namespace bounded_height_framework.height_bound_framework

namespace power_sum_coefficient_bounds

theorem sum_le_product_plus_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  nlinarith

theorem recursive_bound_step_power_sum_coefficient_bounds {d q s l m κ j : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hj : j ≤ d + 1) :
    power_sum_coefficient_sequence d q s l m κ j ≤ bound_q_s_l_m q s l m + power_sum_coefficient_sequence d q s l m κ (d + 1) := by
  cases j with
  | zero =>
    have h : bound_s_l_m_alt s l m ≤ bound_q_m q m * bound_s_l_m_alt s l m :=
      Nat.le_mul_of_pos_left _ (by unfold bound_q_m; positivity)
    simp only [power_sum_coefficient_sequence, bound_q_s_l_m]
    omega
  | succ i =>
    have h : (8 * d) ^ (i + 1) ≤ (8 * d) ^ (d + 1) := Nat.pow_le_pow_right (by omega) hj
    simp only [power_sum_coefficient_sequence]
    exact le_add_left (Nat.mul_le_mul_right _ h)

theorem linear_lower_bound_power_sum_coefficient_bounds {d q s l m κ : ℕ} (hd : 1 ≤ d) : 8 * d ≤ power_sum_coefficient_sequence d q s l m κ (d + 1) := by
  have h₁ : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have h₂ : 1 ≤ bound_with_kappa q s l m κ := by unfold bound_with_kappa; omega
  simp only [power_sum_coefficient_sequence]
  calc 8 * d ≤ (8 * d) ^ (d + 1) := h₁
    _ ≤ (8 * d) ^ (d + 1) * bound_with_kappa q s l m κ := Nat.le_mul_of_pos_right _ h₂

end power_sum_coefficient_bounds

open power_sum_coefficient_bounds in
theorem parameter_size_constraints_instance : power_sum_coefficient_bounds := by
  intro s m κ d q t hd hq
  have hr : 18 ≤ q_t_bound q t := by unfold q_t_bound; nlinarith
  have hl : 5 * s + 2 ≤ s_q_t_bound s q t := by
    have h : 5 ≤ 6 * (t + 1) * (q + 1) := by nlinarith
    have h' := Nat.mul_le_mul_right (s + 1) h
    unfold s_q_t_bound
    omega
  have hK : 12 ≤ bound_q_m q m := by unfold bound_q_m; nlinarith
  have hlast := linear_lower_bound_power_sum_coefficient_bounds (q := q) (s := s) (l := s_q_t_bound s q t) (m := m) (κ := κ) hd
  have hC : composite_bound_height_bound_framework_4 s m κ d q t = 100 * d * q * q_t_bound q t ^ 4 *
      (bound_q_m q m + bound_m_times_base s (s_q_t_bound s q t) m + bound_q_s_l_m q s (s_q_t_bound s q t) m +
        power_sum_coefficient_sequence d q s (s_q_t_bound s q t) m κ (d + 1)) := rfl
  generalize q_t_bound q t = r at hr hC ⊢
  generalize s_q_t_bound s q t = l at hl hC hlast ⊢
  generalize hS : bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence d q s l m κ (d + 1) = S at hC
  have hSK : bound_q_m q m + power_sum_coefficient_sequence d q s l m κ (d + 1) ≤ S := by omega
  have h_sum_def_2 : ∀ j ≤ d, power_sum_coefficient_sequence d q s l m κ j ≤ S := fun j hj => by
    have := recursive_bound_step_power_sum_coefficient_bounds (s := s) (l := l) (m := m) (κ := κ) (by omega : 1 ≤ q) hd (by omega : j ≤ d + 1)
    omega
  have h_r_le_r_pow4 : r ^ 2 + 10 ≤ r ^ 4 := by nlinarith [pow_le_pow_left₀ (by omega : 0 ≤ 18) hr 2]
  generalize hR : r ^ 4 = R at hC h_r_le_r_pow4 ⊢
  have hS1 : 1 ≤ S := by omega
  have hR1 : 1 ≤ R := by omega
  have h_q_in_omega_set : 1 ≤ d * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have q_ne_zero_x : 1 ≤ q * R := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hP : 100 * R ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * R * (d * q) by ring]; exact Nat.le_mul_of_pos_right _ h_q_in_omega_set
  have h_divides_2 : 100 * d ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * d * (q * R) by ring]; exact Nat.le_mul_of_pos_right _ q_ne_zero_x
  have h_pow_bound_3 : 100 * d * q ≤ 100 * d * q * R := Nat.le_mul_of_pos_right _ hR1
  have h_weighted_homog_sum : 100 * d * q * R ≤ composite_bound_height_bound_framework_4 s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_right _ hS1
  have hSC : S ≤ composite_bound_height_bound_framework_4 s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_left _ (by nlinarith)
  refine ⟨fun j hj => (h_sum_def_2 j hj).trans hSC, ?_, by omega, by omega, ?_, ?_, by omega, hl, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · have : m + 1 ≤ bound_q_m q m := by unfold bound_q_m; nlinarith
    omega
  · have h := sum_le_product_plus_one (a := 100 * d * q * R) (b := S) (by nlinarith) hS1
    rw [← hC] at h
    nlinarith
  · have h : 100 * d * q * R * (bound_q_m q m + 8 * d) ≤ composite_bound_height_bound_framework_4 s m κ d q t := by
      rw [hC]; exact Nat.mul_le_mul_left _ (by omega)
    nlinarith
