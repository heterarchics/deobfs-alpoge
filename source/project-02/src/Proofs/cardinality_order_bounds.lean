import Proofs.flat_one_index_poly
import Proofs.minkowski_discriminant_bound
import Proofs.height_valuation_number_field

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.One
open entropy_decomposition_determinant NumberField Module bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.height_bound_framework bounded_height_framework.height_bound_framework.step_case

namespace flat_one_condition_d

theorem card_eq_formula_flat_one_cardinality_and_order_bounds_2 (r : ℕ) : Fintype.card (combinatorial_data_structure r) = 3 * (r ^ 2 + 1) := by
  simp [combinatorial_data_structure, Fintype.card_prod, Fintype.card_option]

theorem card_eq_formula_flat_one_cardinality_and_order_bounds_3 (r : ℕ) : Fintype.card (move_type r) = 2 + 9 * (r ^ 2 + 1) := by
  simp [move_type, combinatorial_data_structure, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  ring

theorem succ_eq_18t (t : ℕ) : digit_weight (t + 1) = 18 * (t + 2) := by
  unfold digit_weight q_t_bound
  ring

theorem order_bounded_by_composite_function (t : ℕ) :
    order t ≤ bound_m_times_base (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) := by
  have hs : 0 < shifted_composite_expr 3 := by norm_num [shifted_composite_expr, composite_expr_plus_2linear, offset_q_plus_four, linear_expr_3q_plus_16]
  have h : 1 ≤ bound_s_l_m (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) := by
    unfold bound_s_l_m height_bound_monomial_system.spectral_decomposition_core
    exact Nat.mul_pos (by positivity) (by omega)
  unfold order bound_m_times_base
  exact Nat.le_mul_of_pos_right _ h

theorem le_flat_one_cardinality_and_order_bounds (t : ℕ) : fiber_card t ≤ frame_degree t := by
  have h1 := order_bounded_by_composite_function t
  have h0 : 1 ≤ order t := by unfold order; omega
  have hm : 1 ≤ digit_weight t := by simp only [digit_weight, q_t_bound]; omega
  have hq : 1 ≤ digit_weight t ^ 2 := Nat.one_le_pow _ _ hm
  have he : 1 ≤ bound_m_times_base (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) := le_trans h0 h1
  have ceiling_quotient_formula := Nat.mul_le_mul_left (digit_weight t ^ 2) he
  have degree_formula_local_embedding_approximation := Nat.mul_le_mul_right (bound_m_times_base (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t))) hq
  unfold fiber_card frame_degree
  apply max_le <;> nlinarith

theorem card_upper_bound_flat_degree_bounds (t : ℕ) : Fintype.card (move_type (digit_weight (t + 1))) ≤ fiber_card (t + 1) := by
  rw [card_eq_formula_flat_one_cardinality_and_order_bounds_3, succ_eq_18t]
  unfold fiber_card
  refine le_trans ?_ (le_max_left _ _)
  rw [succ_eq_18t]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem card_le_flat_one_cardinality_and_order_bounds_3 (t : ℕ) : Fintype.card (combinatorial_data_structure (digit_weight (t + 1))) ≤ fiber_card (t + 1) := by
  rw [card_eq_formula_flat_one_cardinality_and_order_bounds_2, succ_eq_18t]
  unfold fiber_card
  refine le_trans ?_ (le_max_left _ _)
  rw [succ_eq_18t]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem card_index_type_times_two_le_norm_bound (t : ℕ) :
    Fintype.card (combinatorial_data_structure (digit_weight (t + 1))) * (Fintype.card Unit + 1) ≤ fiber_card (t + 1) := by
  rw [card_eq_formula_flat_one_cardinality_and_order_bounds_2, Fintype.card_unit, succ_eq_18t]
  unfold fiber_card
  refine le_trans ?_ (le_max_left _ _)
  rw [succ_eq_18t]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem real_valued_main_identity_for_number_field (t : ℕ) (F : Type) [Field F] [NumberField F] :
    (ratio_def (t + 1) : ℝ) * m3_bound_coefficient (order (t + 1)) F =
      (iterated_degree_bound_function_flat_one_main t : ℝ) * ((1 + Real.log (finrank ℚ F)) ^ 2 + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
  simp only [m3_bound_coefficient, iterated_degree_bound_function_flat_one_main]
  push_cast
  ring

theorem real_inequality_u_N_h (u N h : ℝ) (hu : 0 < u) (hN : (1 + 1 / u) * N ≤ h) : N ≤ (1 - 1 / (u + 1)) * h := by
  have hc : 0 ≤ 1 - 1 / (u + 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have e : (1 - 1 / (u + 1)) * ((1 + 1 / u) * N) = N := by
    field_simp
    ring
  calc N = (1 - 1 / (u + 1)) * ((1 + 1 / u) * N) := e.symm
    _ ≤ (1 - 1 / (u + 1)) * h := mul_le_mul_of_nonneg_left hN hc

end flat_one_condition_d

open flat_one_condition_d in
theorem holds_flat_one_main : flat_one_condition_d := by
  intro hcov E C hE hC t F _ _ x hx0 hx1
  by_contra hlt
  push_neg at hlt
  have hessian_def : Real.log |(discr F : ℝ)| / finrank ℚ F = normalized_log_discriminant_algebraic_number_theory_minkowski F := rfl
  rw [hessian_def] at hlt
  push_cast at hlt
  set l : ℝ := 1 + Real.log (finrank ℚ F)
  set L : ℝ := normalized_log_discriminant_algebraic_number_theory_minkowski F
  set D : ℝ := (iterated_degree_bound_function_flat_one_main t : ℝ)
  set K : ℝ := (C t (frame_degree (t + 1)) : ℝ)
  have hN := nonneg_bounded_height_framework x
  have hL : 0 ≤ L := house_degree_nonneg F
  have hd : (1 : ℝ) ≤ l := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg h1]
  have hX : l ^ 2 ≤ l ^ E t := pow_le_pow_right₀ hd (hE t)
  have h_log_height_nonneg_4 : 0 ≤ l ^ 2 := by positivity
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hu : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hs : 0 ≤ (1 + 1 / ((t : ℝ) + 1)) * diophantine_approximation_height_bounds.normalized_varying_places_height x := mul_nonneg (by positivity) hN
  have hDL : 0 ≤ D * L := mul_nonneg hD0 hL
  have hDX : D * l ^ 2 ≤ D * l ^ E t := mul_le_mul_of_nonneg_left hX hD0
  have hKX : 0 ≤ K * l ^ E t := mul_nonneg hK0 (le_trans h_log_height_nonneg_4 hX)
  have h_normalized_height : diophantine_approximation_height_bounds.normalized_varying_places_height x ≤ (1 - 1 / (((t + 1 : ℕ) : ℝ) + 1)) * diophantine_approximation_height_bounds.ht x := by
    push_cast
    exact real_inequality_u_N_h _ _ _ hu (by nlinarith)
  have hsize : (ratio_def (t + 1) : ℝ) * m3_bound_coefficient (order (t + 1)) F ≤ diophantine_approximation_height_bounds.ht x := by
    rw [real_valued_main_identity_for_number_field]
    nlinarith
  obtain ⟨c, h_cont_diff_8, has_deriv_at_smul_single, hgen⟩ := hcov F x (t + 1) hx0 hx1 hsize h_normalized_height
  have hθ := hC t F (move_type (digit_weight (t + 1))) (combinatorial_data_structure (digit_weight (t + 1))) (combinatorial_data_structure (digit_weight (t + 1))) Unit (frame_degree (t + 1)) c
    Sum.inl (card_upper_bound_flat_degree_bounds t) (card_le_flat_one_cardinality_and_order_bounds_3 t) (card_index_type_times_two_le_norm_bound t) (le_flat_one_cardinality_and_order_bounds (t + 1)) has_deriv_at_smul_single hgen
  nlinarith

end bounded_height_framework.Flat.One
