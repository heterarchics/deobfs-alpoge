import Proofs.height_bound_framework

section

noncomputable section
namespace bounded_height_framework.height_bound_framework
open bounded_height_framework.height_bound_monomial_system

private theorem key_real_inequality_height_bound_framework_4 {T q s u r l K' h o A N : ℝ} (hT : 8 ≤ T) (hq : 3 ≤ q) (hs : 0 ≤ s)
    (hu : 1 ≤ u)
    (hr : r = 6 * q * u) (hl : l = 6 * u * (q + 1) * (s + 1)) (hK : 4 * q ≤ K') (hh : 0 < h)
    (ho : 0 ≤ o)
    (h_o_le_h : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h) (hA : A ≤ q * h + o)
    (hN : N ≤ (q - 2 - 1 / u) * h) :
    (K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o)
        - T * ((r - 1) * l - (s + 1) * r) / r * (q * h - A + o) + h ≤
      T * (l - (2 * s + 1)) * (K' * (h - o) + (1 - 2 / r) * A - N - o) := by
  have hu0 : 0 < u := by linarith
  replace hK : 12 ≤ K' := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have norm_inv_two_real_le_one : 2 ≤ r := by rw [hr]; nlinarith
  have h4 : 4 ≤ u * (q + 1) := by nlinarith
  have l_lower_bound : 24 * (s + 1) ≤ l := by
    rw [hl]; nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0:ℝ) ≤ s + 1)]
  have valuation_subring_integral_2 : 0 ≤ T := by linarith
  set G := T * (l - (2 * s + 1)) with hG
  have h_min_spec : 0 ≤ G := mul_nonneg valuation_subring_integral_2 (by linarith)
  set c := T * s + T * (l - 4 * s - 2) / r with hc
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg valuation_subring_integral_2 hs)
      (div_nonneg (mul_nonneg valuation_subring_integral_2 (by linarith)) hr0.le)
  have hA' : c * A ≤ c * (q * h + o) := mul_le_mul_of_nonneg_left hA hc0
  have hN' : G * N ≤ G * ((q - 2 - 1 / u) * h) := mul_le_mul_of_nonneg_left hN h_min_spec
  have h3 : G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o =
      G * (2 + 2 / (3 * u)) * h - 2 * G * o / r := by
    rw [hr]; field_simp; ring
  have h5 : G * (2 / (3 * u)) = T * (4 * (q + 1) * (s + 1)) - T * (2 * (2 * s + 1)) / (3 * u) := by
    rw [hG, hl]; field_simp; ring
  have reduction_coordinate_height_dichotomy : T * (2 * (2 * s + 1)) / (3 * u) ≤ T * (2 * (2 * s + 1)) / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h7 : 13 * T ≤ G * (2 + 2 / (3 * u)) - 2 * T * (l + s) := by
    have e : G * (2 + 2 / (3 * u)) = 2 * G + G * (2 / (3 * u)) := by ring
    rw [e, h5, hG]
    nlinarith [mul_nonneg (mul_nonneg valuation_subring_integral_2 (by linarith : (0:ℝ) ≤ q - 3))
        (by linarith : (0:ℝ) ≤ s + 1),
      mul_nonneg valuation_subring_integral_2 hs]
  have z_sub_x_ne_zero : 13 * T * h ≤ (G * (2 + 2 / (3 * u)) - 2 * T * (l + s)) * h :=
    mul_le_mul_of_nonneg_right h7 hh.le
  have h_sub_ne_zero : 2 * G * o / r ≤ G * o := by
    rw [div_le_iff₀ hr0]; nlinarith [mul_nonneg h_min_spec ho]
  have eval_sum_result : 2 * T * (l + s) * o ≤ 3 * G * o := by
    apply mul_le_mul_of_nonneg_right _ ho; rw [hG]; nlinarith
  have hd_one_one : 12 * G * o ≤ K' * G * o := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK h_min_spec) ho
  have e : G * (K' * (h - o) + (1 - 2 / r) * A - N - o) -
      ((K' * G + 2 * T * (l + s)) * (h + o)
        - (T * (l - (s + 1)) - T * l / r) * (q * h - A + o) + h) =
      (c * (q * h + o) - c * A) + (G * ((q - 2 - 1 / u) * h) - G * N) +
      (G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o) - 2 * K' * G * o
        - 2 * T * (l + s) * (h + o) - h := by
    rw [hc, hG]; ring
  have hgr : T * ((r - 1) * l - (s + 1) * r) / r = T * (l - (s + 1)) - T * l / r := by
    field_simp; ring
  rw [hgr]
  rw [h3] at e
  have height_product_bound : 8 * h ≤ T * h := mul_le_mul_of_nonneg_right hT hh.le
  linarith

private theorem nonnegativity_of_linear_combination {K D g q h o A : ℝ} (hg : 0 ≤ g)
    (h_le_add : g * (q * h + o) ≤ K * (h + o))
    (hD : 0 ≤ D) (h_sum_nonneg : 0 ≤ h + o) (h_poly_coeff_nonneg : 0 ≤ A) :
    0 ≤ (K + D) * (h + o) - g * (q * h - A + o) := by
  have h1 : g * (q * h - A + o) ≤ g * (q * h + o) := mul_le_mul_of_nonneg_left (by linarith) hg
  nlinarith [mul_nonneg hD h_sum_nonneg]

private theorem bounded_by_ratio {q r : ℕ} {h o A J : ℝ} (w : move_type r → ℝ) (hq : 2 ≤ q)
    (hr : 0 < r)
    (left_kernel_of_one_minus_eps : 0 < J) (ho : 0 ≤ o) : height_bound_max_expression q r (piecewise_weight_function q r h o A J w) = (h + o) / J := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have e1 : piecewise_weight_function q r h o A J w move_type.index_zero_index_type_constructors_3 = (h + o) / J := by simp [piecewise_weight_function]
  have e2 : piecewise_weight_function q r h o A J w move_type.index_one_index_type_constructors_3 = (h + o) / J := by simp [piecewise_weight_function]
  have eval_rename_sum_inr_eq_aeval_map : piecewise_weight_function q r h o A J w move_type.beta = (q * h - A + o) / (r * J) := by simp [piecewise_weight_function]
  have bounded_rational_projection_from_linear_map : piecewise_weight_function q r h o A J w move_type.index_type_constructor = (A + o) / J := by simp [piecewise_weight_function]
  have hb : ((r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J) / q ≤ (h + o) / J := by
    rw [show (r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J = (q * h + 2 * o) / J by
      field_simp; ring]
    rw [div_div, div_le_div_iff₀ (by positivity) left_kernel_of_one_minus_eps]
    nlinarith [mul_nonneg ho left_kernel_of_one_minus_eps.le]
  rw [height_bound_max_expression, e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, max_eq_left hb, max_self]

theorem main_bound_prop_j0_height_bound_framework_4_2 : main_bound_prop_j0_height_bound_framework_4_3 := by
  intro d q t s m κ h o A N w hd hq hh ho h_o_le_h h_poly_coeff_nonneg hA hN
  have hr0 : 0 < q_t_bound q t := by unfold q_t_bound; positivity
  have norm_inv_two_real_le_one : 2 ≤ q_t_bound q t := by unfold q_t_bound; nlinarith
  have h_log_bound_13 : 6 * (s + 1) ≤ s_q_t_bound s q t := by
    have : 6 * 1 * 1 * (s + 1) ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega
    unfold s_q_t_bound; omega
  have group_action_jet_smoothness : 2 * s + 1 ≤ s_q_t_bound s q t := by omega
  have lead_neq_r : (s + 1) * q_t_bound q t ≤ (q_t_bound q t - 1) * s_q_t_bound s q t := by
    calc (s + 1) * q_t_bound q t ≤ s_q_t_bound s q t := by
          unfold q_t_bound s_q_t_bound
          calc (s + 1) * (6 * q * (t + 1)) = 6 * (t + 1) * q * (s + 1) := by ring
            _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr; omega
      _ ≤ (q_t_bound q t - 1) * s_q_t_bound s q t := Nat.le_mul_of_pos_left _ (by omega)
  have hP : 4 * q ≤ bound_q_m q m := by unfold bound_q_m; nlinarith
  have hk : 10 * (2 * bound_q_m q m + 9 * d * q) ≤ composite_natural_number_function s m κ d q t := by
    have h_q_in_omega_set : 1 ≤ d * q := by nlinarith
    have h1 : 100 * d * q * bound_q_m q m ≤ composite_natural_number_function s m κ d q t := by
      unfold composite_natural_number_function global_bound_constant
      calc 100 * d * q * bound_q_m q m = 100 * d * q * 1 * (bound_q_m q m + 0 + 0 + 0) := by ring
        _ ≤ _ := by gcongr <;> first | exact Nat.one_le_pow _ _ hr0 | exact Nat.zero_le _
    nlinarith [Nat.mul_le_mul h_q_in_omega_set (show 12 ≤ bound_q_m q m by omega)]
  set l := s_q_t_bound s q t with hl
  set T : ℝ := (spectral_decomposition_core m : ℝ) with hT
  set K' : ℝ := (bound_q_m q m : ℝ) with hK'
  have cast_expansion_eq : 8 ≤ T := by rw [hT, spectral_decomposition_core]; push_cast; nlinarith
                                         [sq_nonneg (m : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hrR : (q_t_bound q t : ℝ) = 6 * q * ((t : ℝ) + 1) := by rw [q_t_bound]; push_cast; ring
  have l_eq_x : (l : ℝ) = 6 * ((t : ℝ) + 1) * (q + 1) * (s + 1) := by
    rw [hl, s_q_t_bound]; push_cast; ring
  have hG : (bound_s_l_m_alt s l m : ℝ) = T * (l - (2 * s + 1)) := by
    rw [bound_s_l_m_alt, Nat.cast_mul, Nat.cast_sub group_action_jet_smoothness]; push_cast; ring
  have hg : (bound_r_s_l_m (q_t_bound q t) s l m : ℝ) =
      T * ((q_t_bound q t - 1) * l - (s + 1) * q_t_bound q t) := by
    rw [bound_r_s_l_m, Nat.cast_mul, Nat.cast_sub lead_neq_r, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ q_t_bound q t)]
    push_cast; ring
  have hK : (bound_q_s_l_m q s l m : ℝ) = K' * (T * (l - (2 * s + 1))) := by rw [bound_q_s_l_m, Nat.cast_mul, hG]
  have hD : (bound_s_l_m s l m : ℝ) = 2 * T * (l + s) := by rw [bound_s_l_m]; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < q_t_bound q t := by exact_mod_cast hr0
  have left_kernel_of_one_minus_eps : 0 < scaling_factor_expression d q m h := by unfold scaling_factor_expression; positivity
  have hW := bounded_by_ratio (h := h) (A := A) w (by omega : 2 ≤ q) hr0 left_kernel_of_one_minus_eps ho
  have hS : recursive_sequence_definition d q (q_t_bound q t) s l m κ
      (piecewise_weight_function q (q_t_bound q t) h o A (scaling_factor_expression d q m h) w) 0 =
      d / scaling_factor_expression d q m h * ((bound_q_s_l_m q s l m + bound_s_l_m s l m) * (h + o)
        - bound_r_s_l_m (q_t_bound q t) s l m / (q_t_bound q t : ℝ) * (q * h - A + o)) := by
    rw [recursive_sequence_definition, hW]; simp only [piecewise_weight_function]; simp
    field_simp
  have log_4_le_3 : (l : ℝ) ≤ 4 * (l - (2 * s + 1)) := by
    have : ((6 * (s + 1) : ℕ) : ℝ) ≤ l := by exact_mod_cast h_log_bound_13
    push_cast at this; linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have valuation_subring_integral_2 : (0 : ℝ) ≤ T := by linarith
  have h_min_spec : 0 ≤ T * ((l : ℝ) - (2 * s + 1)) := mul_nonneg valuation_subring_integral_2 (by linarith)
  have hP' : 4 * (q : ℝ) ≤ K' := by rw [hK']; exact_mod_cast hP
  have hgl : (bound_r_s_l_m (q_t_bound q t) s l m : ℝ) / q_t_bound q t ≤ T * l := by
    rw [div_le_iff₀ hr']
    have : bound_r_s_l_m (q_t_bound q t) s l m ≤ spectral_decomposition_core m * (l * q_t_bound q t) := by
      unfold bound_r_s_l_m
      exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
          (by rw [Nat.mul_comm l]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    have : (bound_r_s_l_m (q_t_bound q t) s l m : ℝ) ≤ spectral_decomposition_core m * (l * q_t_bound q t) := by exact_mod_cast this
    rw [hT]; linarith
  have nonneg_product_2 : 0 ≤ (q : ℝ) * h + o := by positivity
  have hX : 0 ≤ ((bound_q_s_l_m q s l m : ℝ) + bound_s_l_m s l m) * (h + o)
      - bound_r_s_l_m (q_t_bound q t) s l m / (q_t_bound q t : ℝ) * (q * h - A + o) := by
    apply nonnegativity_of_linear_combination (by positivity) _ (by positivity) (by positivity) h_poly_coeff_nonneg
    rw [hK]
    have e1 := mul_le_mul_of_nonneg_right hgl nonneg_product_2
    have e2 := mul_le_mul_of_nonneg_right log_4_le_3 valuation_subring_integral_2
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_right hP' (mul_nonneg h_min_spec hh.le)
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ K' by linarith) (mul_nonneg h_min_spec ho)
    have bounded_height_and_index_main_implication := mul_le_mul_of_nonneg_right e2 nonneg_product_2
    linarith only [e1, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication]
  refine ⟨by rw [hS]; exact mul_nonneg (by positivity) hX, ?_⟩
  have h_k_le_d : (10 * (2 * K' + 9 * d * q) : ℝ) ≤ composite_natural_number_function s m κ d q t := by
    rw [hK']; exact_mod_cast hk
  have h_bound_ratio : 1 / (composite_natural_number_function s m κ d q t : ℝ) ≤ d / scaling_factor_expression d q m h * h := by
    rw [show (d : ℝ) / scaling_factor_expression d q m h * h = 1 / (10 * (2 * K' + 9 * d * q)) by
      unfold scaling_factor_expression; rw [hK']; field_simp]
    exact one_div_le_one_div_of_le (by positivity) h_k_le_d
  have triple_product_bound : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h := by
    rw [hK] at h_o_le_h; linarith only [h_o_le_h, mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) ho]
  have key := key_real_inequality_height_bound_framework_4 (u := (t : ℝ) + 1) cast_expansion_eq hq' hs0
      (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
    hrR l_eq_x hP' hh ho triple_product_bound hA hN
  have nonneg_product : 0 ≤ (d : ℝ) / scaling_factor_expression d q m h := by positivity
  have F_a_relation := mul_le_mul_of_nonneg_left key nonneg_product
  rw [hS, hK, hD, hG, hg]
  calc _ ≤ (d : ℝ) / scaling_factor_expression d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((q_t_bound q t - 1) * l - (s + 1) * q_t_bound q t) / q_t_bound q t * (q * h - A + o)) +
          d / scaling_factor_expression d q m h * h := by gcongr
    _ = (d : ℝ) / scaling_factor_expression d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((q_t_bound q t - 1) * l - (s + 1) * q_t_bound q t) / q_t_bound q t *
              (q * h - A + o) + h) := by ring
    _ ≤ _ := F_a_relation
    _ = _ := by ring

end bounded_height_framework.height_bound_framework
