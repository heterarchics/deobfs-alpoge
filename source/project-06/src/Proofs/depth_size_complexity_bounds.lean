import Proofs.transcendence_degree_bounds_2
import Proofs.tower_function_monotonicity

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_valuation_framework
open tower_function_monotonicity

namespace size_depth_complexity_upper_bounds

variable {g x : ℕ}

theorem log_product_exponential_bound (S : ℕ) : Nat.log 2 ((lift_scale_factor 1 S : ℕ+) : ℕ) ≤ S * 2 ^ S * S := by
  have e : ((lift_scale_factor 1 S : ℕ+) : ℕ) = (2 ^ S).factorial ^ S := by
    simp only [lift_scale_factor, PNat.pow_coe, PNat.mul_coe, PNat.one_coe, one_mul]
    try rfl
  rw [e]
  calc Nat.log 2 ((2 ^ S).factorial ^ S) ≤ Nat.log 2 (2 ^ (S * 2 ^ S * S)) := by
        refine Nat.log_mono_right ?_
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (Nat.factorial_le_pow _) S
    _ = S * 2 ^ S * S := Nat.log_pow (by norm_num) _

theorem size_depth_eq_bound (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : size (depth g) = sub_fin_succ 4 x := by
  rw [depth, hX]
  rfl

theorem lower_bounds_on_x (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : 10 ^ 15 ≤ x ∧ 4 * g + 2 ≤ x ∧ threshold_power (g + 1) 2 ≤ x ∧
    (0 + 11) ^ (2 * 9) ≤ x := by
  subst hX
  have hp : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (by norm_num) (Nat.le_mul_of_pos_right (10 ^ 24) hp)
  · nlinarith
  · rw [threshold_power, show (1000 * (g + 1 + 1)) ^ 2 = 10 ^ 6 * (g + 2) ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by norm_num)
  · exact le_trans (by norm_num) (Nat.le_mul_of_pos_right (10 ^ 24) hp)

theorem le_bound_size_depth_complexity_upper_bounds_2 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : size_bound_transcendence_degree_height_bounds g ≤ sub_fin_succ 4 (x + 1) := by
  have hc := (lower_bounds_on_x hX).2.2.1
  rw [size_bound_transcendence_degree_height_bounds, depth, hX]
  have hs : sub_fin_succ 2 x + threshold_power (g + 1) 2 ≤ sub_fin_succ 2 (x + 1) :=
    tower_succ_bound_sum (h := 1) le_rfl (tower_le_implies_le_of_le hc) le_rfl le_rfl
  exact (tower_monotone_right 2 hs).trans_eq (tower_composition_tower_function_monotonicity 2 (x + 1) 2)

theorem count_scaled (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : fiber_card g ≤ sub_fin_succ 5 (x + 2) := by
  rw [fiber_card]
  exact two_pow_a_le_bound (tower_succ_bound_add (le_bound_size_depth_complexity_upper_bounds_2 hX) le_rfl)

theorem size_sum_le_bound (hX : 10 ^ 24 * (g + 2) ^ 2 = x) :
    size (fiber_card g + threshold_power (fiber_card g) 4) ≤ sub_fin_succ 7 (x + 7) := by
  have hc := count_scaled hX
  have h_pow_le_3 := (lower_bounds_on_x hX).1
  generalize fiber_card g = C at hc ⊢
  rw [threshold_power]
  have spectrum_map_comp : C + 1 ≤ sub_fin_succ 5 (x + 3) := tower_succ_bound_add hc (by omega)
  have h_finrank_bound_4 : 1000 ≤ sub_fin_succ 5 x := tower_le_implies_le_of_le (le_trans (by norm_num) h_pow_le_3)
  have hm : 1000 * (C + 1) ≤ sub_fin_succ 5 (x + 4) := tower_succ2_bound_product h_finrank_bound_4 spectrum_map_comp (by omega) (by omega)
  have exponential_inverse_for_level_two : 1000 * (C + 1) * (1000 * (C + 1)) ≤ sub_fin_succ 5 (x + 5) := tower_succ2_bound_product hm hm (by omega) (by omega)
  have exp_inv_level_two : (1000 * (C + 1)) ^ 4 ≤ sub_fin_succ 5 (x + 6) := by
    calc (1000 * (C + 1)) ^ 4 = 1000 * (C + 1) * (1000 * (C + 1)) * (1000 * (C + 1) * (1000 * (C + 1))) := by
          ring
      _ ≤ sub_fin_succ 5 (x + 6) := tower_succ2_bound_product exponential_inverse_for_level_two exponential_inverse_for_level_two (by omega) (by omega)
  have hsum : C + (1000 * (C + 1)) ^ 4 ≤ sub_fin_succ 5 (x + 7) := tower_succ_bound_sum hc exp_inv_level_two (by omega) (by omega)
  exact (tower_monotone_right 2 hsum).trans_eq (tower_composition_tower_function_monotonicity 5 (x + 7) 2)

theorem size_depth_product_le_bound (hX : 10 ^ 24 * (g + 2) ^ 2 = x) :
    size (depth g) * (size (fiber_card g + 1) + Nat.log 2 (positive_bound g : ℕ) + 3) ≤ sub_fin_succ 8 (x + 12) := by
  have h_pow_le_3 := (lower_bounds_on_x hX).1
  have hc1 : fiber_card g + 1 ≤ sub_fin_succ 5 (x + 3) := tower_succ_bound_add (count_scaled hX) (by omega)
  have h1 : size (fiber_card g + 1) ≤ sub_fin_succ 8 (x + 9) :=
    tower_monotone_both_args_tower_function_monotonicity ((tower_monotone_right 2 hc1).trans_eq (tower_composition_tower_function_monotonicity 5 (x + 3) 2)) (by norm_num) (by omega)
  have h2 : Nat.log 2 (positive_bound g : ℕ) ≤ sub_fin_succ 8 (x + 9) := by
    rw [positive_bound]
    refine (log_product_exponential_bound _).trans ?_
    have hS := size_sum_le_bound hX
    generalize size (fiber_card g + threshold_power (fiber_card g) 4) = S at hS ⊢
    have valuation_subring_integrality_6 : S ≤ sub_fin_succ 8 (x + 7) := tower_monotone_both_args_tower_function_monotonicity hS (by norm_num) le_rfl
    have h_iter_le : 2 ^ S ≤ sub_fin_succ 8 (x + 7) := two_pow_a_le_bound hS
    have hS2 : S * 2 ^ S ≤ sub_fin_succ 8 (x + 8) := tower_succ2_bound_product valuation_subring_integrality_6 h_iter_le (by omega) (by omega)
    exact tower_succ2_bound_product hS2 valuation_subring_integrality_6 (by omega) (by omega)
  have h3 : 3 ≤ sub_fin_succ 8 x := tower_le_implies_le_of_le (le_trans (by norm_num) h_pow_le_3)
  have h12 : size (fiber_card g + 1) + Nat.log 2 (positive_bound g : ℕ) ≤ sub_fin_succ 8 (x + 10) :=
    tower_succ_bound_sum h1 h2 (by omega) (by omega)
  have hsum : size (fiber_card g + 1) + Nat.log 2 (positive_bound g : ℕ) + 3 ≤ sub_fin_succ 8 (x + 11) :=
    tower_succ_bound_sum h12 h3 (by omega) (by omega)
  have hd : size (depth g) ≤ sub_fin_succ 8 (x + 11) := by
    rw [size_depth_eq_bound hX]
    exact tower_monotone_both_args_tower_function_monotonicity le_rfl (by norm_num) (by omega)
  exact tower_succ2_bound_product hd hsum (by omega) (by omega)

theorem le_bound_size_depth_complexity_upper_bounds_4 (hF : four_distinct_indices.growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : triple_bound_transcendence_degree_height_bounds g ≤ sub_fin_succ 8 (x + 13) := by
  obtain ⟨h_pow_le_3, hg, -, hE⟩ := lower_bounds_on_x hX
  have hβ := le_bound_size_depth_complexity_upper_bounds_2 hX
  have hG := (hF 0).2.1 9 (2 ^ size_bound_transcendence_degree_height_bounds g)
  rw [triple_bound_transcendence_degree_height_bounds, nested_power_index]
  generalize size_bound_transcendence_degree_height_bounds g = β at hβ hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  have etale_lifting_3 : 0 + 2 ^ β + 2 ≤ 2 ^ (β + 1 + 1) := by
    have e : 2 ^ (β + 1 + 1) = 4 * 2 ^ β := by ring
    have := Nat.one_le_two_pow (n := β)
    omega
  have h_norm_sq_2 : β + 1 + 1 ≤ sub_fin_succ 4 (x + 3) := tower_succ_bound_add (tower_succ_bound_add hβ le_rfl) le_rfl
  have weight_decomp_proximity : E ≤ sub_fin_succ 4 x := tower_le_implies_le_of_le hE
  have house_pow_le_pow_house : (0 + 2 ^ β + 2) ^ E ≤ sub_fin_succ 5 (x + 4) :=
    calc (0 + 2 ^ β + 2) ^ E ≤ (2 ^ (β + 1 + 1)) ^ E := Nat.pow_le_pow_left etale_lifting_3 E
      _ = 2 ^ ((β + 1 + 1) * E) := (pow_mul 2 (β + 1 + 1) E).symm
      _ ≤ sub_fin_succ 5 (x + 4) := two_pow_a_le_bound (tower_succ2_bound_product h_norm_sq_2 weight_decomp_proximity (by omega) (by omega))
  have h_extra_7 := hG.trans house_pow_le_pow_house
  generalize (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] (2 ^ β) = F at h_extra_7 ⊢
  have hB : 2 ^ β ≤ sub_fin_succ 5 (x + 1) := two_pow_a_le_bound hβ
  have h1 : 2 ^ β * F ≤ sub_fin_succ 5 (x + 5) := tower_succ2_bound_product hB h_extra_7 (by omega) (by omega)
  have h2 : 1 + 2 ^ β * F ≤ sub_fin_succ 5 (x + 6) :=
    tower_succ_bound_sum (tower_le_implies_le_of_le (le_trans (by norm_num) h_pow_le_3)) h1 (by omega) (by omega)
  have h3 : 2 ^ β * (1 + 2 ^ β * F) ≤ sub_fin_succ 5 (x + 7) := tower_succ2_bound_product hB h2 (by omega) (by omega)
  have h4 : g + 1 + 2 ^ β * (1 + 2 ^ β * F) ≤ sub_fin_succ 5 (x + 8) :=
    tower_succ_bound_sum (tower_le_implies_le_of_le (by omega : g + 1 ≤ x)) h3 (by omega) (by omega)
  generalize g + 1 + 2 ^ β * (1 + 2 ^ β * F) = p at h4 ⊢
  have h5 : p + 1 ≤ sub_fin_succ 5 (x + 9) := tower_succ_bound_add h4 (by omega)
  have hq : (p + 1) * (p + 1) ≤ sub_fin_succ 5 (x + 10) := tower_succ2_bound_product h5 h5 (by omega) (by omega)
  have hq4 : (p + 1) * (p + 1) * ((p + 1) * (p + 1)) ≤ sub_fin_succ 5 (x + 11) := tower_succ2_bound_product hq hq (by omega) (by omega)
  have six_fifths_q_le_pow5 : (p + 1) * (p + 1) * ((p + 1) * (p + 1)) * (p + 1) ≤ sub_fin_succ 5 (x + 12) :=
    tower_succ2_bound_product hq4 h5 (by omega) (by omega)
  have reduction_coordinate_height_dichotomy : 10 ^ 15 * (p + 1) ^ 5 ≤ sub_fin_succ 5 (x + 13) :=
    calc 10 ^ 15 * (p + 1) ^ 5 = 10 ^ 15 * ((p + 1) * (p + 1) * ((p + 1) * (p + 1)) * (p + 1)) := by ring
      _ ≤ sub_fin_succ 5 (x + 13) := tower_succ2_bound_product (tower_le_implies_le_of_le h_pow_le_3) six_fifths_q_le_pow5 (by omega) (by omega)
  exact (tower_monotone_right 3 reduction_coordinate_height_dichotomy).trans_eq (tower_composition_tower_function_monotonicity 5 (x + 13) 3)

end size_depth_complexity_upper_bounds

open size_depth_complexity_upper_bounds in
theorem module_main : transcendence_degree_height_bounds.size_depth_complexity_upper_bounds := by
  intro hF g d c
  obtain ⟨x, hX⟩ : ∃ x, 10 ^ 24 * (g + 2) ^ 2 = x := ⟨_, rfl⟩
  have hc : c ≤ sub_fin_succ 8 (x + 12) := size_depth_product_le_bound hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · have one_minus_s_sq : x + 14 ≤ 10 ^ 25 * (g + 1) ^ 2 := by
      rw [← hX]
      nlinarith [Nat.zero_le (g * g)]
    rw [functor_natural_number_computation]
    exact (tower_succ2_bound_product hc (le_bound_size_depth_complexity_upper_bounds_4 hF hX) (by omega) (by omega)).trans (tower_monotone_right 8 one_minus_s_sq)
  · obtain ⟨m, hM⟩ : ∃ m, 10 ^ 24 * (g + d + 2) ^ 2 = m := ⟨_, rfl⟩
    have hxm : x ≤ m := by
      rw [← hX, ← hM]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    have hn : g + 1 + d + 1 ≤ m := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    have h4 : 10 ^ 4 ≤ m := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    have h_linear_bound : m + 13 ≤ 10 ^ 25 * (g + d + 1) ^ 2 := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    rw [error_schedule_ab, functor_natural_number_computation]
    generalize g + 1 + d + 1 = n at hn ⊢
    have h1 : n * n ≤ sub_fin_succ 2 (m + 1) := tower_succ2_bound_product (tower_le_implies_le_of_le hn) (tower_le_implies_le_of_le hn) (by omega) (by omega)
    have h2 : n * n * n ≤ sub_fin_succ 2 (m + 2) := tower_succ2_bound_product h1 (tower_le_implies_le_of_le hn) (by omega) (by omega)
    have h_poly_ineq_2 : 10 ^ 4 * n ^ 3 ≤ sub_fin_succ 2 (m + 3) :=
      calc 10 ^ 4 * n ^ 3 = 10 ^ 4 * (n * n * n) := by ring
        _ ≤ sub_fin_succ 2 (m + 3) := tower_succ2_bound_product (tower_le_implies_le_of_le       h4) h2 (by omega) (by omega)
    have house_pow_le_pow_house : 2 ^ (10 ^ 4 * n ^ 3) ≤ sub_fin_succ 4 (m + 3) :=
      tower_monotone_both_args_tower_function_monotonicity (two_pow_a_le_bound h_poly_ineq_2) (by norm_num) le_rfl
    have nonvanishing_log_representation : size_bound_transcendence_degree_height_bounds g + 1 ≤ sub_fin_succ 4 (m + 3) := tower_succ_bound_add (le_bound_size_depth_complexity_upper_bounds_2 hX) (by omega)
    have hA : 2 ^ (10 ^ 4 * n ^ 3) * (size_bound_transcendence_degree_height_bounds g + 1) ≤ sub_fin_succ 4 (m + 4) :=
      tower_succ2_bound_product house_pow_le_pow_house nonvanishing_log_representation (by omega) (by omega)
    have frame_condition : sub_fin_succ 4 (2 ^ (10 ^ 4 * n ^ 3) * (size_bound_transcendence_degree_height_bounds g + 1)) ≤ sub_fin_succ 8 (m + 12) :=
      tower_monotone_both_args_tower_function_monotonicity ((tower_monotone_right 4 hA).trans_eq (tower_composition_tower_function_monotonicity 4 (m + 4) 4)) (by norm_num) (by omega)
    have hc' : c ≤ sub_fin_succ 8 (m + 12) := tower_monotone_both_args_tower_function_monotonicity hc le_rfl (by omega)
    exact (tower_succ2_bound_product hc' frame_condition (by omega) (by omega)).trans (tower_monotone_right 8 h_linear_bound)
  · rw [size_depth_eq_bound hX]
    exact tower_le_implies_le_of_le (lower_bounds_on_x hX).2.1
  · rw [functor_natural_number_computation, func_g_fourth]
    refine tower_monotone_right 8 ?_
    have h : (g + 2) ^ 2 + 1 ≤ 10 * (g + 1) ^ 2 := by
      rw [show (g + 2) ^ 2 + 1 = g * g + 4 * g + 5 by ring, show 10 * (g + 1) ^ 2 = 10 * (g * g) + 20 * g + 10 by ring]
      omega
    calc 10 ^ 25 * ((g + 2) ^ 2 + 1) ^ 2 ≤ 10 ^ 25 * (10 * (g + 1) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
      _ = 10 ^ 27 * (g + 1) ^ 4 := by ring

end bounded_height_framework.transcendence_degree_height_bounds
