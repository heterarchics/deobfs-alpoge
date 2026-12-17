import Proofs.ackermann_growth_bounds_7

namespace bounded_height_framework_2.gaussian_theta_transformations

open height_discriminant_degree_bounds

private theorem lcm_le_product (a b : ℕ) : Nat.lcm a b ≤ a * b := by
  rcases Nat.eq_zero_or_pos (a * b) with h | h
  · rcases Nat.mul_eq_zero.mp h with rfl | rfl <;> simp
  · exact Nat.le_of_dvd h (Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a))

private theorem complex_expression_bounded_by_power (A b b' f n o j : ℕ) (hA : 512 ≤ A) (hb : b ≤ A)
    (hb' : b' ≤ A) (hf : f ≤ A) (hn : n ≤ A) (ho : o ≤ A) (hj : j ≤ A) :
    4 * (2 * Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1)) (Nat.lcm (2 * n) (2 * 2)))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j ≤ A ^ 19 := by
  have hmb : max b 1 ≤ A := max_le hb (by omega)
  have max_bounded : max b' 1 ≤ A := max_le hb' (by omega)
  have lcm_divides : Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1)) (Nat.lcm (2 * n) (2 * 2)))
      ≤ 4 * ((f * (2 * max b 1) * (4 * max b' 1)) * (2 * n * (2 * 2))) :=
    (lcm_le_product _ _).trans (Nat.mul_le_mul_left _ ((lcm_le_product _ _).trans
      (Nat.mul_le_mul_left _ (lcm_le_product _ _))))
  have hc : 100663296 ≤ A ^ 6 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hA 6)
  calc 4 * (2 * Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1))
          (Nat.lcm (2 * n) (2 * 2)))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j
      ≤ 4 * (2 * (4 * ((f * (2 * max b 1) * (4 * max b' 1)) * (2 * n * (2 * 2))))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j := by gcongr
    _ ≤ 4 * (2 * (4 * ((A * (2 * A) * (4 * A)) * (2 * A * (2 * 2))))) *
        (2 * A) * (2 * A * 4 * 12) * (4 * A * (2 * A * 4)) *
        (A * (2 * A) * (4 * A)) * A * A := by gcongr
    _ = 100663296 * A ^ 13 := by ring
    _ ≤ A ^ 6 * A ^ 13 := Nat.mul_le_mul_right _ hc
    _ = A ^ 19 := by ring

theorem inductive_step_bound_conclusion : inductive_step_bound_gaussian_theta_transformations := by
  intro h_house_bound_3 house_pow_le_pow_house hz h_eval_product hframe r k m ge_pow_two h_proximity hr hm h_covering_condition h_null_space_bound g
  have homogeneous_ideal_mem : ack 4 (g + 5) ≤ shifted_ackermann r g := ack_mono_left (g + 5) hr
  have hA : 512 ≤ shifted_ackermann r g :=
    le_trans (by norm_num)
      ((h_house_bound_3 0).trans ((ack_mono_right 4 (by omega : 0 + 5 ≤ g + 5)).trans homogeneous_ideal_mem))
  calc explicit_bound_formula_height_discriminant_degree_bounds k m frame_nat_bound_a ceiling_function_nat
          (fun g => theta_bound_formula g (capped_threshold_value g)) (fun _ => 4) (fun _ => 12) ge_pow_two h_proximity g
      ≤ shifted_ackermann r g ^ 19 :=
        complex_expression_bounded_by_power _ _ _ _ _ _ _ hA ((hz g).trans homogeneous_ideal_mem) ((h_eval_product g).trans homogeneous_ideal_mem)
          ((hframe g).trans homogeneous_ideal_mem) (hm g) (h_covering_condition g) (h_null_space_bound g)
    _ ≤ shifted_ackermann r g ^ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ shifted_ackermann (r + 15) g := house_pow_le_pow_house r (g + 5) (shifted_ackermann r g) 5 le_rfl

end bounded_height_framework_2.gaussian_theta_transformations

