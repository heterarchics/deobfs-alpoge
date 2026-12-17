import Proofs.residue_map_valuation_core

noncomputable section
namespace bounded_height_framework.valuation_geometric_conditions
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main valuation_derivation_core

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {E : Derivation K F F} {u θ η : Fin 4 → F} {δ : F → F}
variable (E u θ η δ) in
def candidate_list : List F := [1, neg_u_ratio u 0, neg_u_ratio u 1, neg_u_ratio u 2, cross_diff_1_2 E u, neg_u_ratio u 0 * entries_in_ring_of_integers E u ^ 7, indicator_pair_gaussian_flat_zeta_2 u * expression_valuation_geometric_conditions_7 E u ^ 4, indicator_pair_gaussian_flat_zeta_2 u * test_polynomial E u θ ^ 4,
  lambda_squared_times_ratio E u θ η δ, finsupp_zmod_p_pow E u θ η δ 1, neg_u_ratio u 0 * expression_valuation_geometric_conditions_5 E u θ η δ ^ 4, neg_u_ratio u 0 * difference_of_coordinate_projections E u 0 3 ^ 8, neg_u_ratio u 0 * majorant_and_smoothness E u δ ^ 8,
  difference_of_coordinate_projections E u 1 3 * difference_of_coordinate_projections E u 0 3 ^ 2 / 56, test_polynomial E u θ - difference_of_coordinate_projections E u 1 3 * difference_of_coordinate_projections E u 0 3 ^ 2 / 56,
  -expression_valuation_geometric_conditions_3 E u θ η δ * difference_of_coordinate_projections E u 0 3 ^ 2 / 56, expression_valuation_geometric_conditions_5 E u θ η δ - -expression_valuation_geometric_conditions_3 E u θ η δ * difference_of_coordinate_projections E u 0 3 ^ 2 / 56,
  δ (neg_u_ratio u 0) / neg_u_ratio u 0 * difference_of_coordinate_projections E u 1 3, δ (neg_u_ratio u 1) / neg_u_ratio u 1 * difference_of_coordinate_projections E u 0 3, δ (neg_u_ratio u 1) / neg_u_ratio u 1,
  expression_valuation_geometric_conditions_3 E u θ η δ / cross_diff_1_2 E u * difference_of_coordinate_projections E u 1 3, difference_of_coordinate_projections E u 1 3]
section
variable {σ : Type} [SetLike σ F] [SubringClass σ F] {O : σ}
variable (E u θ η δ O) in
structure valuation_subring_closure_valuation_geometric_conditions : Prop extends four_element_configuration E u θ η where
  lifted_point_value : ∀ g ∈ O, E g ∈ O
  generator_difference : ∀ g ∈ O, δ g ∈ O
  g : ∀ i, i ≠ 0 → neg_u_ratio u i ∈ O ∧ (neg_u_ratio u i)⁻¹ ∈ O
  c : ∀ i, θ i ∈ O ∧ η i ∈ O
  seven_inverse_in_valuation_subring : (7 : F)⁻¹ ∈ O
variable (h : valuation_subring_closure_valuation_geometric_conditions E u θ η δ O)
include h
omit [CharZero F] in
theorem valuation_subring_closure_valuation_geometric_conditions.all : ∀ i, i ≠ 0 → difference_of_coordinate_projections E u i 3 ∈ O ∧ E (difference_of_coordinate_projections E u i 3) ∈ O ∧ eta_minus_eta_plus_delta_shift E u θ η δ i 3 ∈ O ∧ δ (neg_u_ratio u i) / neg_u_ratio u i ∈ O :=
  fun i hi => by
    have a : difference_of_coordinate_projections E u i 3 ∈ O := by
      rw [← h.tofour_element_configuration.eval_of_permuted_equals_coefficient, derivative_ratio_valuation_dichotomy_main, div_eq_mul_inv]; exact mul_mem (h.lifted_point_value _ (h.g i hi).1) (h.g i hi).2
    exact ⟨a, h.lifted_point_value _ a, add_mem (sub_mem (h.c i).2 (h.c 3).2) (h.generator_difference _ (sub_mem a (sub_mem (h.c i).1 (h.c 3).1))),
      by rw [div_eq_mul_inv]; exact mul_mem (h.generator_difference _ (h.g i hi).1) (h.g i hi).2⟩
omit [CharZero F] in
theorem valuation_subring_closure_valuation_geometric_conditions.indicator_pair_gaussian_flat_zeta_2 : ∃ r ∈ O, indicator_pair_gaussian_flat_zeta_2 u = neg_u_ratio u 0 * r :=
  ⟨_, mul_mem (h.g 1 (by decide)).1 (pow_mem (h.g 2 (by decide)).2 3), by rw [valuation_geometric_conditions.indicator_pair_gaussian_flat_zeta_2]; ring⟩
theorem valuation_subring_closure_valuation_geometric_conditions.elliptic_curve_x_map : ∃ β ∈ O, ∃ β' ∈ O, test_polynomial E u θ = difference_of_coordinate_projections E u 1 3 * (E (difference_of_coordinate_projections E u 0 3) + difference_of_coordinate_projections E u 0 3 ^ 2 / 7) + β * difference_of_coordinate_projections E u 0 3 + β' := by
  obtain ⟨_, _, -⟩ := h.all 1 (by decide)
  have := (h.c 0).1; have := (h.c 3).1; have := h.seven_inverse_in_valuation_subring
  exact ⟨12 * 7⁻¹ * difference_of_coordinate_projections E u 1 3 * (θ 0 - θ 3) - E (difference_of_coordinate_projections E u 1 3) - difference_of_coordinate_projections E u 1 3 ^ 2, by vr,
    -(6 * 7⁻¹ * difference_of_coordinate_projections E u 1 3 * (θ 0 - θ 3) ^ 2), by vr, by simp only [test_polynomial, expression_valuation_geometric_conditions_7, single_element, difference_minus_theta_gap]; ring⟩
omit [CharZero F] in
theorem valuation_subring_closure_valuation_geometric_conditions.threshold_count : cross_diff_1_2 E u ∈ O ∧ expression_valuation_geometric_conditions_3 E u θ η δ ∈ O ∧ ((cross_diff_1_2 E u)⁻¹ ∈ O → finsupp_zmod_p_pow E u θ η δ 1 ∈ O) := by
  obtain ⟨_, _, _, _⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  have : expression_valuation_geometric_conditions_3 E u θ η δ ∈ O := by rw [expression_valuation_geometric_conditions_3]; vr
  exact ⟨by rw [cross_diff_1_2, single_element]; vr, this, fun _ => by rw [finsupp_zmod_p_pow, div_eq_mul_inv (expression_valuation_geometric_conditions_3 E u θ η δ)]; vr⟩
theorem valuation_subring_closure_valuation_geometric_conditions.linear_expression (M0 : cross_diff_1_2 E u ≠ 0) {r r' : F} (hr : r ∈ O) (hr' : r' ∈ O) (e : δ (entries_in_ring_of_integers E u) = entries_in_ring_of_integers E u * r + r')
    (h0 : δ (neg_u_ratio u 0) / neg_u_ratio u 0 ∈ O) : ∃ β ∈ O, ∃ β' ∈ O,
      expression_valuation_geometric_conditions_5 E u θ η δ = -expression_valuation_geometric_conditions_3 E u θ η δ * (E (difference_of_coordinate_projections E u 0 3) + difference_of_coordinate_projections E u 0 3 ^ 2 / 7) + β * difference_of_coordinate_projections E u 0 3 + β' := by
  obtain ⟨_, _, _, -⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  obtain ⟨_, _, -⟩ := h.threshold_count
  have := h.seven_inverse_in_valuation_subring
  obtain ⟨n, hn⟩ : ∃ n, n = r * cross_diff_1_2 E u - (eta_minus_eta_plus_delta_shift E u θ η δ 1 3 * E (difference_of_coordinate_projections E u 2 3) - eta_minus_eta_plus_delta_shift E u θ η δ 2 3 * E (difference_of_coordinate_projections E u 1 3)) +
    cross_diff_1_2 E u * (δ (neg_u_ratio u 0) / neg_u_ratio u 0) * 7⁻¹ := ⟨_, rfl⟩
  have : n ∈ O := by rw [hn]; vr
  refine ⟨n - expression_valuation_geometric_conditions_3 E u θ η δ * (difference_of_coordinate_projections E u 2 3 - difference_of_coordinate_projections E u 1 3) * 7⁻¹, by vr, (difference_of_coordinate_projections E u 2 3 - difference_of_coordinate_projections E u 1 3) * n +
    expression_valuation_geometric_conditions_3 E u θ η δ * (E (difference_of_coordinate_projections E u 1 3) - E (difference_of_coordinate_projections E u 2 3)) + r' * cross_diff_1_2 E u, by vr, ?_⟩
  have e1 := mul_div_cancel₀ (expression_valuation_geometric_conditions_3 E u θ η δ) M0
  rw [expression_valuation_geometric_conditions_5, finsupp_zmod_p_pow, lambda_squared_times_ratio, e, hn]
  generalize expression_valuation_geometric_conditions_3 E u θ η δ / cross_diff_1_2 E u = ρ at e1
  simp only [expression_valuation_geometric_conditions_3, single_element, entries_in_ring_of_integers, map_add, map_sub] at e1 ⊢
  linear_combination -(difference_of_coordinate_projections E u 0 3 - difference_of_coordinate_projections E u 1 3 + difference_of_coordinate_projections E u 2 3) * difference_of_coordinate_projections E u 0 3 / 7 * e1
theorem valuation_subring_closure_valuation_geometric_conditions.higher_power_membership (h0 : neg_u_ratio u 0 ∈ O ∧ (neg_u_ratio u 0)⁻¹ ∈ O) : neg_u_ratio u 0 * entries_in_ring_of_integers E u ^ 7 ∈ O ∧ valuation_geometric_conditions.indicator_pair_gaussian_flat_zeta_2 u * expression_valuation_geometric_conditions_7 E u ^ 4 ∈ O ∧
    valuation_geometric_conditions.indicator_pair_gaussian_flat_zeta_2 u * test_polynomial E u θ ^ 4 ∈ O ∧ lambda_squared_times_ratio E u θ η δ ∈ O ∧ (cross_diff_1_2 E u ≠ 0 → neg_u_ratio u 0 * expression_valuation_geometric_conditions_5 E u θ η δ ^ 4 ∈ O) ∧
    neg_u_ratio u 0 * difference_of_coordinate_projections E u 0 3 ^ 8 ∈ O ∧ neg_u_ratio u 0 * majorant_and_smoothness E u δ ^ 8 ∈ O := by
  obtain ⟨_, _, _, _⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  obtain ⟨_, _, -⟩ := h.threshold_count
  obtain ⟨r, _, e⟩ := h.indicator_pair_gaussian_flat_zeta_2
  obtain ⟨b, _, b', _, e'⟩ := h.elliptic_curve_x_map
  have := h.seven_inverse_in_valuation_subring; have := h0.1
  have c : difference_of_coordinate_projections E u 0 3 ∈ O := by rw [← h.tofour_element_configuration.eval_of_permuted_equals_coefficient, derivative_ratio_valuation_dichotomy_main, div_eq_mul_inv]; exact mul_mem (h.lifted_point_value _ h0.1) h0.2
  have x : δ (neg_u_ratio u 0) / neg_u_ratio u 0 ∈ O := by rw [div_eq_mul_inv]; exact mul_mem (h.generator_difference _ h0.1) h0.2
  have g : entries_in_ring_of_integers E u ∈ O := by rw [entries_in_ring_of_integers]; vr
  have := h.lifted_point_value _ c; have := h.lifted_point_value _ g; have dg := h.generator_difference _ g
  refine ⟨by vr, by rw [e, expression_valuation_geometric_conditions_7, single_element]; vr, by rw [e, e', div_eq_mul_inv]; vr, by rw [lambda_squared_times_ratio, single_element, single_element]; vr, fun M0 => ?_, by vr,
    by rw [majorant_and_smoothness]; vr⟩
  obtain ⟨b, _, b', _, e⟩ := h.linear_expression M0 (zero_mem _) dg (by ring) x
  rw [e, div_eq_mul_inv]; vr
end

theorem last_active_index {w v : Valuation F Γ} {t : F} {Y : Γ} (boolean_component_weight : theory_with_continuous_lub K v) (ht : valuation_int_part (v t) = 1)
    (h : valuation_subring_closure_valuation_geometric_conditions E u θ η δ v.valuationSubring) (hd : ∀ g, v (δ g) ≤ v g) (hm : valuation_int_part (v (neg_u_ratio u 0)) = (8 : ℕ))
    (bounded_vanishing_extends : ∀ x ∈ candidate_list E u θ η δ, ∀ y ∈ candidate_list E u θ η δ, v y < v x → w y < w x) (unit_divisor : v (cross_diff_1_2 E u) = 1) (va : v (difference_of_coordinate_projections E u 1 3) = 1)
    (valuation_span_power_height_bound : v (neg_u_ratio u 0 * expression_valuation_geometric_conditions_5 E u θ η δ ^ 4) = 1) (h2 : w 2 < 1) (weight_of_special_elements_equals_one : w (cross_diff_1_2 E u) = 1) (q_coeff_base : w (difference_of_coordinate_projections E u 1 3) = 1)
    (hY : w 2 ≤ Y) (hz : w (neg_u_ratio u 0 * test_polynomial E u θ ^ 4) ≤ w 2 ^ 12) (hA : w (finsupp_zmod_p_pow E u θ η δ 1) ≤ Y)
    (left_kernel_of_one_minus_eps : w (neg_u_ratio u 0 * majorant_and_smoothness E u δ ^ 8) < w 2 ^ 8) : w (neg_u_ratio u 0 * expression_valuation_geometric_conditions_5 E u θ η δ ^ 4) < Y ^ 4 := by
  have permuted_u_nonzero := h.tofour_element_configuration.permuted_u_nonzero 0
  have M0 : cross_diff_1_2 E u ≠ 0 := fun z => by simpa [z] using unit_divisor
  have x0 : δ (neg_u_ratio u 0) / neg_u_ratio u 0 ∈ v.valuationSubring := by
    show v _ ≤ 1
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 permuted_u_nonzero))]; exact hd _
  obtain ⟨r, hr, e⟩ := valuation_le_implies_subring_multiple (hd (entries_in_ring_of_integers E u))
  obtain ⟨b, g23_has_valuation_one, b', product_le_exponential, e1⟩ := h.linear_expression M0 hr (zero_mem _) (by linear_combination e) x0
  obtain ⟨c, c1, c', matrix_divisibility_implies_subspace_preservation, e2⟩ := h.elliptic_curve_x_map
  have l1 := (lead boolean_component_weight ht h.lifted_point_value permuted_u_nonzero hm (neg_mem h.threshold_count.2.1) g23_has_valuation_one product_le_exponential (by rwa [h.tofour_element_configuration.eval_of_permuted_equals_coefficient]) (by omega)).2.2 rfl (Or.inr valuation_span_power_height_bound)
  have height_2_decomposition := (lead (X := test_polynomial E u θ) boolean_component_weight ht h.lifted_point_value permuted_u_nonzero hm va.le c1 matrix_divisibility_implies_subspace_preservation (by rwa [h.tofour_element_configuration.eval_of_permuted_equals_coefficient]) (by omega)).2.2 rfl
  rw [h.tofour_element_configuration.eval_of_permuted_equals_coefficient] at l1 height_2_decomposition
  replace height_2_decomposition := height_2_decomposition (Or.inl (by
    rw [← valuation_span_power_height_bound, map_mul, map_mul, map_pow, map_pow, v.map_eq_of_sub_lt l1.1]
    simp only [map_div₀, map_mul, va, l1.2.1]))
  have period_matrix_col0 := w.map_eq_of_sub_lt (bounded_vanishing_extends _ (by simp [candidate_list]) _ (by simp [candidate_list]) l1.1)
  have between_points_inequality := w.map_eq_of_sub_lt (bounded_vanishing_extends _ (by simp [candidate_list]) _ (by simp [candidate_list]) height_2_decomposition.1)
  have p2 : 0 < w 2 := zero_lt_iff.2 (w.ne_zero_iff.2 two_ne_zero)
  have h_w56_cubed : w 56 = w 2 ^ 3 := by
    rw [show (56 : F) = 2 ^ 3 * 7 by norm_num, map_mul, map_pow,
      unit_preservation_under_close_approx (x := 7) h2 w.map_one (le_of_log_le_log (r := 3) (ofNat_mem _ _) (by norm_num)), mul_one]
  have sz : ∀ α X, w X = w (α * difference_of_coordinate_projections E u 0 3 ^ 2 / 56) → w (neg_u_ratio u 0 * X ^ 4) * w 2 ^ 12 =
      w (neg_u_ratio u 0 * difference_of_coordinate_projections E u 0 3 ^ 8) * w α ^ 4 := fun α X e => by
    rw [map_mul, map_pow, e, show 12 = 3 * 4 from rfl, pow_mul, ← h_w56_cubed]
    simp only [← map_pow, ← map_mul]
    congr 1; ring
  have s1 := sz _ _ period_matrix_col0
  have s2 := (sz _ _ between_points_inequality).ge.trans (mul_le_mul' hz le_rfl)
  rw [q_coeff_base, one_pow, mul_one] at s2
  have inverse_complexity_factor : w (-expression_valuation_geometric_conditions_3 E u θ η δ) = w (expression_valuation_geometric_conditions_3 E u θ η δ / cross_diff_1_2 E u * difference_of_coordinate_projections E u 1 3) := by
    rw [Valuation.map_neg, map_mul, map_div₀, weight_of_special_elements_equals_one, q_coeff_base, div_one, mul_one]
  have covering_property_fast_growing_bounds_algebraic : 0 < Y ^ 4 := pow_pos (p2.trans_le hY) 4
  refine lt_of_mul_lt_mul_right (a := w 2 ^ 12) ?_ zero_le'
  rw [s1]
  rcases le_or_gt (w (-expression_valuation_geometric_conditions_3 E u θ η δ)) Y with k | k
  · refine (mul_le_mul' s2 (pow_le_pow_left' k 4)).trans_lt ?_
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left covering_property_fast_growing_bounds_algebraic (pow_lt_one₀ zero_le' h2 (by norm_num))) (pow_pos p2 12)
  · have product_le_c_m_sq_both_le_m : w (δ (neg_u_ratio u 1) / neg_u_ratio u 1) = w (expression_valuation_geometric_conditions_3 E u θ η δ / cross_diff_1_2 E u * difference_of_coordinate_projections E u 1 3) :=
      w.map_eq_of_sub_lt (hA.trans_lt (k.trans_eq inverse_complexity_factor))
    have product_le_c_m_sq_one_le_cm : v (δ (neg_u_ratio u 1) / neg_u_ratio u 1) = 1 := le_antisymm (h.all 1 (by decide)).2.2.2 (le_of_not_gt fun z =>
      (bounded_vanishing_extends _ (by simp [candidate_list]) _ (by simp [candidate_list]) (by
        rwa [map_mul, map_div₀ v (expression_valuation_geometric_conditions_3 E u θ η δ), unit_divisor, va, ← Valuation.map_neg v (expression_valuation_geometric_conditions_3 E u θ η δ), l1.2.1, div_one, mul_one])).ne product_le_c_m_sq_both_le_m)
    have product_le_c_m_sq_one_le_cm_sym : w (majorant_and_smoothness E u δ) = w (δ (neg_u_ratio u 1) / neg_u_ratio u 1 * difference_of_coordinate_projections E u 0 3) :=
      w.map_sub_eq_of_lt_right (bounded_vanishing_extends _ (by simp [candidate_list]) _ (by simp [candidate_list]) (by
        rw [map_mul, map_mul, va, product_le_c_m_sq_one_le_cm, mul_one, one_mul]; exact lt_of_le_of_lt x0 l1.2.2))
    rw [map_mul, map_pow, product_le_c_m_sq_one_le_cm_sym, map_mul, product_le_c_m_sq_both_le_m, ← inverse_complexity_factor, mul_pow, mul_left_comm, ← map_pow w (difference_of_coordinate_projections E u 0 3), ← map_mul] at left_kernel_of_one_minus_eps
    refine lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 2 zero_le' ?_) (mul_le_mul' (pow_le_pow_left' hY 4) le_rfl)
    rw [mul_pow, ← pow_mul, pow_two, mul_assoc, mul_comm _ (w _ ^ (4 * 2))]
    refine (mul_le_mul' s2 le_rfl).trans_lt ((mul_lt_mul_of_pos_left left_kernel_of_one_minus_eps (mul_pos (pow_pos p2 12) (pow_pos p2 12))).trans_eq ?_)
    simp only [← pow_add, ← pow_mul]

theorem existence_valuation_divisor {κ : Type} [Field κ] {G : valuation_structure_valuation_derivation_core κ} {z P a b : κ} {t : Fin 3 → κ} (hz : z ∉ G.C) (ht : ∀ i, t i ∈ G.C ∧ t i ≠ 0)
    (e : t 0 = t 1 + t 2) (ha : a ∈ G.C) (hb : b ∈ G.C) (hP : G.H z 4 P) (h0 : b ≠ 0 ∨ a = 0 ∧ P ≠ 0)
    (h : ∀ d, G.v d z < 1 → G.v d (P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2) ≤ G.v d z ^ 4) :
    ∃ d i, G.v d (1 + t i * z) < 1 ∧ G.v d P = 1 := by
  have two := G.two
  have c0 := (ht 0).1; have c1 := (ht 1).1; have matrix_divisibility_implies_subspace_preservation := (ht 2).1
  have z0 := valuation_structure_valuation_derivation_core.t_ne_zero_lemma hz
  have hN : G.H z 4 (P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2) := by hh
  obtain ⟨k, hk, eval2_hom_from_base⟩ : ∃ k ∈ G.C, P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2 = k * z ^ 4 := by
    refine ⟨_, G.reg _ fun d => ?_, (div_mul_cancel₀ _ (pow_ne_zero 4 z0)).symm⟩
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((G.v d).ne_zero_iff.2 z0)) 4)]
    exact (lt_or_ge (G.v d z) 1).elim (h d) fun c => by simpa [max_eq_right c] using hN d
  by_contra no
  have key : ∀ i, k + b ^ 2 * t i ^ 2 = 0 := fun i => by
    obtain ⟨d, hd⟩ : ∃ d, G.v d (1 + t i * z) < 1 := by_contra fun c => hz (by
      have := G.C.inv_mem (G.reg (1 + t i * z)⁻¹ fun d => by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt fun y => c ⟨d, y⟩))
      rw [inv_inv] at this
      have := mul_mem (G.C.inv_mem (ht i).1) (sub_mem this (one_mem _))
      rwa [add_sub_cancel_left, inv_mul_cancel_left₀ (ht i).2] at this)
    have derivation_pair_in_closure : G.v d z = 1 := by
      have := (G.v d).map_one_add_of_lt hd
      rwa [show 1 + (1 + t i * z) = t i * z by c2 two, two, map_mul, valuation_structure_valuation_derivation_core.stdBasis_x (ht i).1 (ht i).2, one_mul] at this
    have r : ∀ {n x}, G.H z n x → G.v d x ≤ 1 := fun c => by simpa [derivation_pair_in_closure] using c d
    obtain ⟨y, hy, eval_mv_poly_map⟩ : ∃ y, G.H z 2 y ∧ (1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z) = (1 + t i * z) * y := by
      fin_cases i
      exacts [⟨(1 + t 1 * z) * (1 + t 2 * z), by hh, mul_assoc _ _ _⟩, ⟨(1 + t 0 * z) * (1 + t 2 * z), by hh,
        show _ = (1 + t 1 * z) * _ by ring⟩, ⟨(1 + t 0 * z) * (1 + t 1 * z), by hh, mul_comm _ _⟩]
    have ci := (ht i).1
    have s1 := mul_lt_one_of_lt_of_le hd (r (show G.H z 3 (a * y + b ^ 2 * z ^ 2 * (1 + t i * z)) by hh))
    rw [← map_mul] at s1
    have s2 := (G.v d).map_add_lt ((r hP).lt_of_ne fun c => no ⟨d, i, hd, c⟩) s1
    rw [show P + (1 + t i * z) * (a * y + b ^ 2 * z ^ 2 * (1 + t i * z)) = (k + b ^ 2 * t i ^ 2) * z ^ 4 by
      c2 two, eval2_hom_from_base + a * eval_mv_poly_map, map_mul, map_pow, derivation_pair_in_closure, one_pow, mul_one] at s2
    exact by_contra fun c => s2.ne (valuation_structure_valuation_derivation_core.stdBasis_x (add_mem hk (mul_mem (pow_mem hb 2) (pow_mem ci 2))) c d)
  have index_three : b = 0 := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (show (b * t 0) ^ 2 = 0 by
    rw [e]; c2 two, key 1 + key 2))).resolve_right (ht 0).2
  obtain ⟨a0, P0⟩ := h0.resolve_left fun c => c index_three
  have := key 0
  rw [index_three] at this eval2_hom_from_base
  rw [a0] at eval2_hom_from_base
  exact P0 (by linear_combination eval2_hom_from_base + z ^ 4 * this)

end bounded_height_framework.valuation_geometric_conditions
