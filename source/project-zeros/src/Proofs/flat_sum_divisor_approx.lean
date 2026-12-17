module
public import Proofs.smooth_number_box_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.smooth_number_induction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
noncomputable section

variable {V : Val} {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {T h i N N' τ u v : ℕ}

lemma flat_sum_existence (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (h2 : 16 * N' ≤ 2 ^ T) (hu : (τ + T) ^ 12 ≤ u)
    (boolean_component_weight : N' * u ≤ v) (hv' : v ≤ 2 ^ T) : ∃ W k, k ≤ T / 4 + 4 ∧ W * 2 ^ k ≤ 24576 * N' ∧ ∀ p : box_parameter,
      dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + p.bounded_complexity_in_range) h → box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i p W (2 ^ k) k u →
      box_without_Q dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i (p + ⟨0, 10 ^ 19 * v, 10 ^ 19 * v, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.clog 2 (16 * N') := ⟨_, rfl⟩
  have hN' : 0 < N' := by have := Nat.one_le_two_pow (n := T / 2 + 1); omega
  have m1 : 16 * N' ≤ 2 ^ m := hm ▸ Nat.le_pow_clog (by norm_num) _
  have double_poly_map : 2 ^ m ≤ 32 * N' := by have := two_pow_clog_le_two_mul (a := 16 * N') (by omega); rw [hm]; omega
  have image_in_domain : m ≤ T := hm ▸ Nat.clog_le_of_le_pow h2
  obtain ⟨η, hη⟩ : ∃ η, η = (m + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (η + 3) / 2 := ⟨_, rfl⟩
  have e1 : 2 ^ (2 * η) ≤ 64 * N' := by
    have : 2 ^ (2 * η) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  have e2 : 16 * N' ≤ 2 ^ (2 * η) := m1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have eval_rename_sum_inr_eq_aeval_map : 2 ^ (2 * θ) ≤ 8 * 2 ^ η := by
    calc 2 ^ (2 * θ) ≤ 2 ^ (η + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 8 * 2 ^ η := by rw [pow_add]; ring
  have bounded_rational_projection_from_linear_map : 3 * 2 ^ η ≤ 2 ^ (2 * θ) :=
    calc 3 * 2 ^ η ≤ 2 ^ (η + 2) := by rw [pow_add]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_pow_split_5 : 2 ^ (2 * η) = 2 ^ η * 2 ^ η := by rw [two_mul, pow_add]
  have h_pow_split_3 : 2 ^ (2 * θ) = 2 ^ θ * 2 ^ θ := by rw [two_mul, pow_add]
  have lub_value : 6 * 2 ^ η * 2 ^ (2 * θ) ≤ 3072 * N' :=
    calc 6 * 2 ^ η * 2 ^ (2 * θ) ≤ 6 * 2 ^ η * (8 * 2 ^ η) := Nat.mul_le_mul_left _ eval_rename_sum_inr_eq_aeval_map
      _ = 48 * 2 ^ (2 * η) := by rw [h_pow_split_5]; ring
      _ ≤ 3072 * N' := by omega
  have tags : ∀ a, a ≤ 3 * T → a ^ 5 ≤ u := fun a ha =>
    calc a ^ 5 ≤ (T * T) ^ 5 := Nat.pow_le_pow_left (ha.trans (Nat.mul_le_mul_right T (by omega))) 5
      _ = T ^ 10 := by ring
      _ ≤ (τ + T) ^ 12 := (Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
      _ ≤ u := hu
  refine ⟨3 * (2 * 2 ^ η) * (2 * 2 ^ θ), θ + 2, by omega, ?_, fun p hF H => ?_⟩
  · calc 3 * (2 * 2 ^ η) * (2 * 2 ^ θ) * 2 ^ (θ + 2) = 8 * (6 * 2 ^ η * 2 ^ (2 * θ)) := by
          rw [h_pow_split_3, pow_add]; ring
      _ ≤ 24576 * N' := by omega
  have h_smooth_bound_2 := step_up_smooth_number_induction_4 (η := θ) (m := 3072 * v) (W := 3 * (2 * 2 ^ η)) (N := 3 * 2 ^ η) (τ := η) bounded_rational_projection_from_linear_map
    (tags _ (by omega))
    (calc 3 * (2 * 2 ^ η) * 2 ^ (2 * θ) * u = 6 * 2 ^ η * 2 ^ (2 * θ) * u := by ring
      _ ≤ 3072 * N' * u := Nat.mul_le_mul_right u lub_value
      _ ≤ 3072 * v := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ boolean_component_weight)
    (monotone_decrease_smooth_number_induction H le_rfl (by rw [pow_add]; omega) (by omega) le_rfl)
  have smooth_number_induction_2 := step_up_smooth_number_induction_4 (η := η) (m := 192 * v) (W := 3) (N := 16 * N') (τ := T) e2 (tags _ (by omega))
    (calc 3 * 2 ^ (2 * η) * u ≤ 3 * (64 * N') * u := Nat.mul_le_mul_right u (Nat.mul_le_mul_left 3 e1)
      _ = 192 * (N' * u) := by ring
      _ ≤ 192 * v := Nat.mul_le_mul_left _ boolean_component_weight) h_smooth_bound_2
  refine replace_prime_smooth_number_induction_3 (step_up_smooth_number_induction_5 (m := v) hT hN h1 hu boolean_component_weight hv' smooth_number_induction_2) ?_ ?_
  all_goals have bound_add_diophantine_approximation_bounds_7 : ∀ p q : box_parameter, p + q = ⟨p.bounded_complexity_in_range + q.bounded_complexity_in_range, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩ :=
    fun _ _ => rfl
  · simp only [box_parameter.Le, bound_add_diophantine_approximation_bounds_7]
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · simpa only [bound_add_diophantine_approximation_bounds_7, Nat.add_zero] using hF

lemma divisor_approximation {x C n L : ℕ} (hx : 0 < x) (hT : 2 ≤ T) (n0 : 0 < n) (hn : n ≤ T) (hL : L ≤ Nat.log 2 T + 1)
    (hu : T ^ (2 * x + C + 10) ≤ u) : ∃ w, n ∣ w ∧ u ≤ x ^ L * w ∧ x ^ L * w ≤ 2 * u ∧ C * (2 * T) ^ 5 ≤ w := by
  have T1 : 1 < T := by omega
  have shifted_weierstrass_p_weierstrass_curve_parametrization : x ^ L ≤ T ^ (2 * x) :=
    calc x ^ L ≤ (2 ^ x) ^ L := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le L
      _ = (2 ^ L) ^ x := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (T ^ 2) ^ x := Nat.pow_le_pow_left (by
          calc 2 ^ L ≤ 2 ^ (Nat.log 2 T + 1) := Nat.pow_le_pow_right (by norm_num) hL
            _ = 2 * 2 ^ Nat.log 2 T := by rw [pow_succ]; ring
            _ ≤ 2 * T := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
            _ ≤ T ^ 2 := by nlinarith) x
      _ = T ^ (2 * x) := by rw [← pow_mul, mul_comm]
  have pow_pos_x_l : 0 < x ^ L := pow_pos hx L
  have K_d_leq_m : x ^ L * n ≤ u :=
    calc x ^ L * n ≤ T ^ (2 * x) * T ^ (C + 10) :=
          Nat.mul_le_mul shifted_weierstrass_p_weierstrass_curve_parametrization (hn.trans (Nat.le_self_pow (by omega) T))
      _ = T ^ (2 * x + C + 10) := by rw [← pow_add]; ring_nf
      _ ≤ u := hu
  have d0 : 0 < x ^ L * n := Nat.mul_pos pow_pos_x_l n0
  refine ⟨(u / (x ^ L * n) + 1) * n, dvd_mul_left _ _, ?_, ?_, ?_⟩
  · have := Nat.lt_div_mul_add (a := u) d0
    nlinarith
  · have := Nat.div_mul_le_self u (x ^ L * n)
    nlinarith
  · refine Nat.le_of_mul_le_mul_left ?_ pow_pos_x_l
    have h5 : C * (2 * T) ^ 5 ≤ T ^ (C + 10) :=
      calc C * (2 * T) ^ 5 ≤ T ^ C * (T * T) ^ 5 :=
            Nat.mul_le_mul (Nat.lt_pow_self T1).le (Nat.pow_le_pow_left (by nlinarith) 5)
        _ = T ^ (C + 10) := by ring
    have := Nat.lt_div_mul_add (a := u) d0
    calc x ^ L * (C * (2 * T) ^ 5) ≤ T ^ (2 * x) * T ^ (C + 10) := Nat.mul_le_mul shifted_weierstrass_p_weierstrass_curve_parametrization h5
      _ = T ^ (2 * x + C + 10) := by rw [← pow_add]; ring_nf
      _ ≤ u := hu
      _ ≤ x ^ L * ((u / (x ^ L * n) + 1) * n) := by nlinarith

end
end entropy_decomposition_determinant.circuit_complexity_encoding.smooth_number_induction
