import Proofs.valuation_subring_props

noncomputable section
namespace bounded_height_framework.valuation_geometric_conditions
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main

variable {K F : Type} [Field K] [Field F] [Algebra K F] (E : Derivation K F F) (u θ η : Fin 4 → F) (δ : F → F)
def difference_of_coordinate_projections (i j : Fin 4) : F := derivative_ratio_valuation_dichotomy_main E (u i) - derivative_ratio_valuation_dichotomy_main E (u j)
def difference_minus_theta_gap (i j : Fin 4) : F := difference_of_coordinate_projections E u i j - (θ i - θ j)
def neg_u_ratio (i : Fin 4) : F := -u i / u 3
def entries_in_ring_of_integers : F := difference_of_coordinate_projections E u 0 3 - difference_of_coordinate_projections E u 1 3 + difference_of_coordinate_projections E u 2 3
def single_element (x y : F) : F := x * E y - y * E x
def eta_minus_eta_plus_delta_shift (i j : Fin 4) : F := η i - η j + δ (difference_minus_theta_gap E u θ i j)
def cross_diff_1_2 : F := single_element E (difference_of_coordinate_projections E u 1 3) (difference_of_coordinate_projections E u 2 3)
def lambda_squared_times_ratio : F := δ (entries_in_ring_of_integers E u) * cross_diff_1_2 E u - eta_minus_eta_plus_delta_shift E u θ η δ 1 3 * single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 2 3) +
  eta_minus_eta_plus_delta_shift E u θ η δ 2 3 * single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 1 3)
def expression_valuation_geometric_conditions_3 : F := difference_of_coordinate_projections E u 1 3 * eta_minus_eta_plus_delta_shift E u θ η δ 2 3 - difference_of_coordinate_projections E u 2 3 * eta_minus_eta_plus_delta_shift E u θ η δ 1 3
def finsupp_zmod_p_pow (i : Fin 4) : F := δ (neg_u_ratio u i) / neg_u_ratio u i - expression_valuation_geometric_conditions_3 E u θ η δ / cross_diff_1_2 E u * difference_of_coordinate_projections E u i 3
def expression_valuation_geometric_conditions_5 : F := lambda_squared_times_ratio E u θ η δ + cross_diff_1_2 E u * entries_in_ring_of_integers E u * finsupp_zmod_p_pow E u θ η δ 0 / 7
def majorant_and_smoothness : F := δ (neg_u_ratio u 0) / neg_u_ratio u 0 * difference_of_coordinate_projections E u 1 3 - δ (neg_u_ratio u 1) / neg_u_ratio u 1 * difference_of_coordinate_projections E u 0 3
def expression_valuation_geometric_conditions_7 : F := single_element E (difference_of_coordinate_projections E u 1 3) (difference_of_coordinate_projections E u 0 3) + difference_of_coordinate_projections E u 0 3 * difference_of_coordinate_projections E u 1 3 * (difference_of_coordinate_projections E u 0 3 - difference_of_coordinate_projections E u 1 3)
def test_polynomial : F := expression_valuation_geometric_conditions_7 E u - 6 / 7 * difference_of_coordinate_projections E u 1 3 * difference_minus_theta_gap E u θ 0 3 ^ 2
def indicator_pair_gaussian_flat_zeta_2 : F := neg_u_ratio u 0 * neg_u_ratio u 1 / neg_u_ratio u 2 ^ 3
def permute_fin4 {α : Type} (m : Fin 4) (x : Fin 4 → α) : Fin 4 → α :=
  ![x, ![x 1, x 0, x 3, x 2], ![x 2, x 3, x 0, x 1], ![x 3, x 2, x 1, x 0]] m
structure four_element_configuration : Prop where
  sum : u 0 + u 1 + u 2 + u 3 = 0
  ne : ∀ i, u i ≠ 0
  sc_nnreal : θ 0 + θ 2 = θ 1 + θ 3
  cylinder_indicator : η 0 + η 2 = η 1 + η 3
  subfield_x : ∀ i, E (θ i) = 0
variable {E u θ η δ} {w : Valuation F Γ}
theorem all_four_holds {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (i : Fin 4) : P i := by
  fin_cases i
  exacts [a, b, c, d]
theorem perm_preserves_property {α : Type} {P : α → Prop} {x : Fin 4 → α} (h : ∀ i, P (x i)) : ∀ m i, P (permute_fin4 m x i) :=
  all_four_holds h (all_four_holds (h 1) (h 0) (h 3) (h 2)) (all_four_holds (h 2) (h 3) (h 0) (h 1)) (all_four_holds (h 3) (h 2) (h 1) (h 0))
theorem perm_commutes_with_indexing {α : Type} (x : Fin 4 → α) (m i : Fin 4) : permute_fin4 m x i = x (permute_fin4 m id i) := by
  fin_cases m <;> fin_cases i <;> rfl
theorem perm_is_injective : ∀ m i j : Fin 4, i ≠ j → permute_fin4 m id i ≠ permute_fin4 m id j := by decide
theorem perm_sends_zero_to_m : ∀ m : Fin 4, permute_fin4 m id 0 = m := by decide
namespace four_element_configuration
variable (h : four_element_configuration E u θ η)
include h
theorem permute_fin4 (m : Fin 4) : four_element_configuration E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) := by
  refine ⟨?_, perm_preserves_property (P := (· ≠ 0)) h.ne m, ?_, ?_, perm_preserves_property (P := fun x => E x = 0) h.subfield_x m⟩ <;> fin_cases m <;>
    simp [valuation_geometric_conditions.permute_fin4] <;>
    first | linear_combination h.sum | linear_combination h.sc_nnreal | linear_combination -h.sc_nnreal | linear_combination h.cylinder_indicator | linear_combination -h.cylinder_indicator
theorem permuted_u_nonzero (i : Fin 4) : neg_u_ratio u i ≠ 0 := div_ne_zero (neg_ne_zero.2 (h.ne i)) (h.ne 3)
theorem eval_of_permuted_equals_coefficient (i : Fin 4) : derivative_ratio_valuation_dichotomy_main E (neg_u_ratio u i) = difference_of_coordinate_projections E u i 3 := by
  rw [neg_u_ratio, valuation_quotient_rule_pairing_valuation_bounds (neg_ne_zero.2 (h.ne i)) (h.ne 3), map_neg, neg_div_neg_eq]; rfl
theorem eval_permuted_u_factorization (i : Fin 4) : E (neg_u_ratio u i) = neg_u_ratio u i * difference_of_coordinate_projections E u i 3 := by rw [← h.eval_of_permuted_equals_coefficient, derivative_ratio_valuation_dichotomy_main, mul_div_cancel₀ _ (h.permuted_u_nonzero i)]
theorem eval_u_factorization (i : Fin 4) : E (u i) = u i * derivative_ratio_valuation_dichotomy_main E (u i) := by rw [derivative_ratio_valuation_dichotomy_main, mul_div_cancel₀ _ (h.ne i)]
theorem sum_three_permuted_u_equals_one : neg_u_ratio u 0 + neg_u_ratio u 1 + neg_u_ratio u 2 = 1 := by
  have := h.ne 3
  simp only [neg_u_ratio]; field_simp; linear_combination -h.sum
theorem weighted_sum_coefficients_zero : neg_u_ratio u 0 * difference_of_coordinate_projections E u 0 3 + neg_u_ratio u 1 * difference_of_coordinate_projections E u 1 3 + neg_u_ratio u 2 * difference_of_coordinate_projections E u 2 3 = 0 := by
  simpa only [map_add, h.eval_permuted_u_factorization, Derivation.map_one_eq_zero] using congrArg E h.sum_three_permuted_u_equals_one
theorem weighted_sum_eval_plus_square_zero : neg_u_ratio u 0 * (E (difference_of_coordinate_projections E u 0 3) + difference_of_coordinate_projections E u 0 3 ^ 2) + neg_u_ratio u 1 * (E (difference_of_coordinate_projections E u 1 3) + difference_of_coordinate_projections E u 1 3 ^ 2) +
    neg_u_ratio u 2 * (E (difference_of_coordinate_projections E u 2 3) + difference_of_coordinate_projections E u 2 3 ^ 2) = 0 := by
  have := congrArg E h.weighted_sum_coefficients_zero
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h.eval_permuted_u_factorization, map_zero] at this
  linear_combination this
theorem eval_of_equals_coefficient (i j : Fin 4) : E (difference_minus_theta_gap E u θ i j) = E (difference_of_coordinate_projections E u i j) := by
  rw [difference_minus_theta_gap, map_sub, map_sub E (θ i), h.subfield_x, h.subfield_x, sub_zero, sub_zero]
theorem linear_relation : difference_minus_theta_gap E u θ 0 3 = entries_in_ring_of_integers E u + difference_minus_theta_gap E u θ 1 3 - difference_minus_theta_gap E u θ 2 3 := by
  simp only [difference_minus_theta_gap, entries_in_ring_of_integers]; linear_combination -h.sc_nnreal
theorem invariant_of_f_and_val_pow4 (m : Fin 4) : indicator_pair_gaussian_flat_zeta_2 (valuation_geometric_conditions.permute_fin4 m u) * expression_valuation_geometric_conditions_7 E (valuation_geometric_conditions.permute_fin4 m u) ^ 4 = indicator_pair_gaussian_flat_zeta_2 u * expression_valuation_geometric_conditions_7 E u ^ 4 := by
  have a1 := congrArg E h.sum
  simp only [map_add, h.eval_u_factorization, map_zero] at a1
  have a2 := congrArg E a1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h.eval_u_factorization, map_zero] at a2
  have key : ∀ i j : Fin 4, ∑ k, u k * ((derivative_ratio_valuation_dichotomy_main E (u i) * (derivative_ratio_valuation_dichotomy_main E (u j) ^ 2 + E (derivative_ratio_valuation_dichotomy_main E (u j))) -
      derivative_ratio_valuation_dichotomy_main E (u j) * (derivative_ratio_valuation_dichotomy_main E (u i) ^ 2 + E (derivative_ratio_valuation_dichotomy_main E (u i)))) + (derivative_ratio_valuation_dichotomy_main E (u i) ^ 2 + E (derivative_ratio_valuation_dichotomy_main E (u i)) -
      (derivative_ratio_valuation_dichotomy_main E (u j) ^ 2 + E (derivative_ratio_valuation_dichotomy_main E (u j)))) * derivative_ratio_valuation_dichotomy_main E (u k) + (derivative_ratio_valuation_dichotomy_main E (u j) - derivative_ratio_valuation_dichotomy_main E (u i)) * (derivative_ratio_valuation_dichotomy_main E (u k) ^ 2 + E (derivative_ratio_valuation_dichotomy_main E (u k)))) = 0 :=
    fun i j => by
      rw [Fin.sum_univ_four]
      linear_combination (derivative_ratio_valuation_dichotomy_main E (u i) * (derivative_ratio_valuation_dichotomy_main E (u j) ^ 2 + E (derivative_ratio_valuation_dichotomy_main E (u j))) -
        derivative_ratio_valuation_dichotomy_main E (u j) * (derivative_ratio_valuation_dichotomy_main E (u i) ^ 2 + E (derivative_ratio_valuation_dichotomy_main E (u i)))) * h.sum + (derivative_ratio_valuation_dichotomy_main E (u i) ^ 2 + E (derivative_ratio_valuation_dichotomy_main E (u i)) -
        (derivative_ratio_valuation_dichotomy_main E (u j) ^ 2 + E (derivative_ratio_valuation_dichotomy_main E (u j)))) * a1 + (derivative_ratio_valuation_dichotomy_main E (u j) - derivative_ratio_valuation_dichotomy_main E (u i)) * a2
  simp only [Fin.sum_univ_four] at key
  have e : expression_valuation_geometric_conditions_7 E (valuation_geometric_conditions.permute_fin4 m u) = valuation_geometric_conditions.permute_fin4 m u 2 * expression_valuation_geometric_conditions_7 E u / u 2 := by
    rw [eq_div_iff (h.ne 2)]
    revert m
    refine all_four_holds ?_ ?_ ?_ ?_ <;> simp only [valuation_geometric_conditions.permute_fin4, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, expression_valuation_geometric_conditions_7, single_element, difference_of_coordinate_projections, map_sub]
    · ring
    · linear_combination key 0 1
    · linear_combination key 1 3
    · linear_combination -key 0 3
  have := h.ne 0; have := h.ne 1; have := h.ne 2; have := h.ne 3
  refine (congrArg (fun z => indicator_pair_gaussian_flat_zeta_2 (valuation_geometric_conditions.permute_fin4 m u) * z ^ 4) e).trans ?_
  clear e
  revert m
  refine all_four_holds ?_ ?_ ?_ ?_ <;> simp only [valuation_geometric_conditions.permute_fin4, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, indicator_pair_gaussian_flat_zeta_2, neg_u_ratio] <;> field_simp
end four_element_configuration

theorem delta_zero_at_zero (h : approximation_sequence 2 w δ) : δ 0 = 0 := by simpa using h.add 0 0
theorem delta_add_mod_valuation_subring (h : approximation_sequence 2 w δ) {x y z : F} (a : w x ≤ w z) (b : w y ≤ w z) :
    ∃ r ∈ w.valuationSubring, δ (x + y) = δ x + δ y + 2 * z * r := by
  obtain ⟨r, hr, e⟩ := valuation_le_implies_subring_multiple (x := δ (x + y) - δ x - δ y) (y := 2 * z) ((h.add x y).trans (by
    rw [map_mul, Nat.cast_ofNat]; exact mul_le_mul' le_rfl (max_le a b)))
  exact ⟨r, hr, by linear_combination e⟩
theorem delta_sub_mod_valuation_subring (h : approximation_sequence 2 w δ) {x y z : F} (a : w x ≤ w z) (b : w y ≤ w z) :
    ∃ r ∈ w.valuationSubring, δ (x - y) = δ x - δ y + 2 * z * r := by
  obtain ⟨r, hr, e⟩ := delta_add_mod_valuation_subring h (w.map_sub_le a b) b
  rw [sub_add_cancel] at e
  exact ⟨-r, neg_mem hr, by linear_combination -e⟩
theorem delta_neg_mod_valuation_subring (h : approximation_sequence 2 w δ) {y z : F} (b : w y ≤ w z) : ∃ r ∈ w.valuationSubring, δ (-y) = -δ y + 2 * z * r := by
  simpa [delta_zero_at_zero h] using delta_sub_mod_valuation_subring h (x := 0) (by simp) b
theorem delta_mul_levniz_rule (h : approximation_sequence 2 w δ) (x y : F) : ∃ r ∈ w.valuationSubring, δ (x * y) = x * δ y + y * δ x + 2 * (x * y) * r := by
  obtain ⟨r, hr, e⟩ := valuation_le_implies_subring_multiple (x := δ (x * y) - x * δ y - y * δ x) (y := 2 * (x * y)) ((h.mul x y).trans_eq (by
    rw [map_mul, map_mul, Nat.cast_ofNat]))
  exact ⟨r, hr, by linear_combination e⟩
theorem unit_preservation_under_close_approx (h2 : w 2 < 1) {x y : F} (a : w y = 1) (b : w (x - y) ≤ w 2) : w x = 1 :=
  (w.map_eq_of_sub_lt ((b.trans_lt h2).trans_eq a.symm)).trans a

variable (E u θ η w) in
structure main_hypothesis_structure_valuation_geometric_conditions_2 (x : F) : Prop extends four_element_configuration E u θ η where
  two : w 2 < 1
  mem_valuation_subring : x ∈ w.valuationSubring
  nested_aeval_evaluation_map : w (neg_u_ratio u 0) = w (x ^ 28)
  g1 : w (neg_u_ratio u 1) = 1
  g2 : w (neg_u_ratio u 2) = 1
  un : ∀ i j, i ≠ j → w (θ i - θ j) = 1
  p1 : w (difference_minus_theta_gap E u θ 1 3) ≤ w 2
  p2 : w (difference_minus_theta_gap E u θ 2 3) ≤ w 2
  poly_grade : w (x ^ 4 * entries_in_ring_of_integers E u) ≤ w 2
namespace main_hypothesis_structure_valuation_geometric_conditions_2
variable [CharZero F] {x : F} (h : main_hypothesis_structure_valuation_geometric_conditions_2 E u θ η w x)
include h
omit [CharZero F] in
theorem seven_inverse_in_valuation_subring : (7 : F)⁻¹ ∈ w.valuationSubring :=
  unit_valuation_inverse_in_subring (unit_preservation_under_close_approx h.two w.map_one (le_of_log_le_log (r := 3) (ofNat_mem _ _) (by norm_num)))
omit [CharZero F] in
theorem g13_has_valuation_one : w (difference_of_coordinate_projections E u 1 3) = 1 := unit_preservation_under_close_approx h.two (h.un 1 3 (by decide)) h.p1
omit [CharZero F] in
theorem g23_has_valuation_one : w (difference_of_coordinate_projections E u 2 3) = 1 := unit_preservation_under_close_approx h.two (h.un 2 3 (by decide)) h.p2
omit [CharZero F] in
theorem zeta_eval_pair : w (x ^ 4 * difference_minus_theta_gap E u θ 0 3) ≤ w 2 := by
  rw [h.tofour_element_configuration.linear_relation, mul_sub, mul_add]
  exact w.map_sub_le (w.map_add_le h.poly_grade ((le_of_log_le_log (pow_mem h.mem_valuation_subring 4) (mul_comm _ _)).trans h.p1))
    ((le_of_log_le_log (pow_mem h.mem_valuation_subring 4) (mul_comm _ _)).trans h.p2)
variable (hz : w (x ^ 7 * test_polynomial E u θ) ≤ w 8)
include hz
theorem discriminant_like_expression_bounded : w (cross_diff_1_2 E u - -(difference_of_coordinate_projections E u 1 3 * difference_of_coordinate_projections E u 2 3 * (difference_of_coordinate_projections E u 2 3 - difference_of_coordinate_projections E u 1 3))) ≤ w 2 := by
  obtain ⟨r, hr, e1⟩ := valuation_le_implies_subring_multiple h.nested_aeval_evaluation_map.le
  obtain ⟨s, hs, e2⟩ := valuation_le_implies_subring_multiple h.zeta_eval_pair
  obtain ⟨t, ht, ratio_bilinear_derivation_difference⟩ := valuation_le_implies_subring_multiple hz
  have := h.mem_valuation_subring; have := h.seven_inverse_in_valuation_subring
  have unit_submodule : difference_of_coordinate_projections E u 1 3 ∈ w.valuationSubring := h.g13_has_valuation_one.le
  · rw [← one_mul (w _), ← h.g2, ← map_mul]
    refine le_of_log_le_log (r := -(r * (4 * x ^ 21 * t + 12 * 7⁻¹ * difference_of_coordinate_projections E u 1 3 * x ^ 20 * s ^ 2))) (by vr) ?_
    simp only [test_polynomial, expression_valuation_geometric_conditions_7, cross_diff_1_2, single_element] at ratio_bilinear_derivation_difference ⊢
    linear_combination difference_of_coordinate_projections E u 1 3 * h.tofour_element_configuration.weighted_sum_eval_plus_square_zero - (E (difference_of_coordinate_projections E u 1 3) + difference_of_coordinate_projections E u 1 3 ^ 2) * h.tofour_element_configuration.weighted_sum_coefficients_zero -
      (difference_of_coordinate_projections E u 1 3 * E (difference_of_coordinate_projections E u 0 3) - difference_of_coordinate_projections E u 0 3 * E (difference_of_coordinate_projections E u 1 3) + difference_of_coordinate_projections E u 0 3 * difference_of_coordinate_projections E u 1 3 * (difference_of_coordinate_projections E u 0 3 - difference_of_coordinate_projections E u 1 3)) * e1 -
      r * x ^ 21 * ratio_bilinear_derivation_difference - r * x ^ 20 * (6 / 7 * difference_of_coordinate_projections E u 1 3) * (x ^ 4 * difference_minus_theta_gap E u θ 0 3 + 2 * s) * e2
theorem gram_determinant_properties : w (cross_diff_1_2 E u) = 1 := unit_preservation_under_close_approx h.two (by
  rw [Valuation.map_neg, map_mul, map_mul, h.g13_has_valuation_one, h.g23_has_valuation_one, unit_preservation_under_close_approx h.two (h.un 2 1 (by decide))
    ((congrArg w (by simp only [difference_minus_theta_gap]; ring)).trans_le (w.map_sub_le h.p2 h.p1)), one_mul, one_mul]) (h.discriminant_like_expression_bounded hz)
theorem valuation_subring_matrix_transfer : x ^ 7 * (single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 1 3) - difference_of_coordinate_projections E u 1 3 * entries_in_ring_of_integers E u * difference_of_coordinate_projections E u 0 3 / 7) ∈ w.valuationSubring ∧
    x ^ 7 * (single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 2 3) - difference_of_coordinate_projections E u 2 3 * entries_in_ring_of_integers E u * difference_of_coordinate_projections E u 0 3 / 7) ∈ w.valuationSubring := by
  have := h.mem_valuation_subring; have := h.seven_inverse_in_valuation_subring; have := unit_valuation_inverse_in_subring h.g13_has_valuation_one
  have unit_submodule : difference_of_coordinate_projections E u 1 3 ∈ w.valuationSubring := h.g13_has_valuation_one.le
  have unit_submodule_one : difference_of_coordinate_projections E u 2 3 ∈ w.valuationSubring := h.g23_has_valuation_one.le
  have monomial_order_type : cross_diff_1_2 E u ∈ w.valuationSubring := (h.gram_determinant_properties hz).le
  have entry_in_O : x ^ 7 * test_polynomial E u θ ∈ w.valuationSubring := hz.trans (show (8 : F) ∈ w.valuationSubring by vr)
  have isomorphism_property_O : x ^ 4 * entries_in_ring_of_integers E u ∈ w.valuationSubring := h.poly_grade.trans h.two.le
  have h_flat_case_cond : θ 0 - θ 3 ∈ w.valuationSubring := (h.un 0 3 (by decide)).le
  have a0 : difference_of_coordinate_projections E u 1 3 ≠ 0 := fun z => by simpa [z] using h.g13_has_valuation_one
  have c1 : x ^ 7 * (single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 1 3) - difference_of_coordinate_projections E u 1 3 * entries_in_ring_of_integers E u * difference_of_coordinate_projections E u 0 3 / 7) ∈ w.valuationSubring := by
    rw [show x ^ 7 * (single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 1 3) - difference_of_coordinate_projections E u 1 3 * entries_in_ring_of_integers E u * difference_of_coordinate_projections E u 0 3 / 7) = -(x ^ 7 * test_polynomial E u θ) -
      x ^ 7 * cross_diff_1_2 E u - difference_of_coordinate_projections E u 1 3 * 7⁻¹ * x ^ 3 * ((6 * difference_of_coordinate_projections E u 1 3 + difference_of_coordinate_projections E u 2 3 - 12 * (θ 0 - θ 3)) *
        (x ^ 4 * entries_in_ring_of_integers E u + x ^ 4 * (difference_of_coordinate_projections E u 1 3 - difference_of_coordinate_projections E u 2 3)) + 6 * x ^ 4 * (θ 0 - θ 3) ^ 2) by
      simp only [test_polynomial, expression_valuation_geometric_conditions_7, cross_diff_1_2, single_element, entries_in_ring_of_integers, difference_minus_theta_gap, map_add, map_sub]; ring]
    vr
  refine ⟨c1, ?_⟩
  rw [show x ^ 7 * (single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 2 3) - difference_of_coordinate_projections E u 2 3 * entries_in_ring_of_integers E u * difference_of_coordinate_projections E u 0 3 / 7) = (difference_of_coordinate_projections E u 1 3)⁻¹ *
    (difference_of_coordinate_projections E u 2 3 * (x ^ 7 * (single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 1 3) - difference_of_coordinate_projections E u 1 3 * entries_in_ring_of_integers E u * difference_of_coordinate_projections E u 0 3 / 7)) +
      x ^ 3 * (x ^ 4 * entries_in_ring_of_integers E u) * cross_diff_1_2 E u) by simp only [cross_diff_1_2, single_element]; field_simp; ring]
  vr
theorem shift {δ' : F → F} {φ : F} (hc : ∀ g, w (δ' g - δ g - φ * E g) ≤ w 2 * w g) :
    w (finsupp_zmod_p_pow E u θ η δ' 1 - finsupp_zmod_p_pow E u θ η δ 1) ≤ w 2 ∧ w (x ^ 7 * (expression_valuation_geometric_conditions_5 E u θ η δ' - expression_valuation_geometric_conditions_5 E u θ η δ)) ≤ w 4 ∧
      (x = 1 → w (lambda_squared_times_ratio E u θ η δ' - lambda_squared_times_ratio E u θ η δ) ≤ w 4) ∧ w (majorant_and_smoothness E u δ' - majorant_and_smoothness E u δ) ≤ w 2 * max 1 (w (difference_of_coordinate_projections E u 0 3)) := by
  have f : ∀ g, ∃ r ∈ w.valuationSubring, δ' g = δ g + φ * E g + 2 * g * r := fun g => by
    obtain ⟨r, hr, e⟩ := valuation_le_implies_subring_multiple ((hc g).trans_eq (map_mul w _ _).symm)
    exact ⟨r, hr, by linear_combination e⟩
  obtain ⟨sum_three_permuted_u_equals_one, _, e0⟩ := f (entries_in_ring_of_integers E u)
  obtain ⟨r1, _, e1⟩ := f (difference_minus_theta_gap E u θ 1 3)
  obtain ⟨r2, _, e2⟩ := f (difference_minus_theta_gap E u θ 2 3)
  obtain ⟨real_inequality_convexity, _, ratio_bilinear_derivation_difference⟩ := f (neg_u_ratio u 0)
  obtain ⟨zmod4_eval_ring_hom, _, bounded_rational_projection_from_linear_map⟩ := f (neg_u_ratio u 1)
  obtain ⟨s1, _, f1⟩ := valuation_le_implies_subring_multiple h.p1
  obtain ⟨s2, _, f2⟩ := valuation_le_implies_subring_multiple h.p2
  obtain ⟨s0, _, pair_zero_eq_encode_decode_state⟩ := valuation_le_implies_subring_multiple h.poly_grade
  obtain ⟨n1, norm_of_two_eq_half⟩ := h.valuation_subring_matrix_transfer hz
  have := h.mem_valuation_subring; have := h.seven_inverse_in_valuation_subring; have := unit_valuation_inverse_in_subring (h.gram_determinant_properties hz)
  have unit_submodule : difference_of_coordinate_projections E u 1 3 ∈ w.valuationSubring := h.g13_has_valuation_one.le
  have unit_submodule_one : difference_of_coordinate_projections E u 2 3 ∈ w.valuationSubring := h.g23_has_valuation_one.le
  have monomial_order_type : cross_diff_1_2 E u ∈ w.valuationSubring := (h.gram_determinant_properties hz).le
  have M0 : cross_diff_1_2 E u ≠ 0 := fun z => by simpa [z] using h.gram_determinant_properties hz
  rw [h.tofour_element_configuration.eval_of_equals_coefficient] at e1 e2
  have d1 : eta_minus_eta_plus_delta_shift E u θ η δ' 1 3 = eta_minus_eta_plus_delta_shift E u θ η δ 1 3 + φ * E (difference_of_coordinate_projections E u 1 3) + 4 * s1 * r1 := by
    simp only [eta_minus_eta_plus_delta_shift]; linear_combination e1 + 2 * r1 * f1
  have d2 : eta_minus_eta_plus_delta_shift E u θ η δ' 2 3 = eta_minus_eta_plus_delta_shift E u θ η δ 2 3 + φ * E (difference_of_coordinate_projections E u 2 3) + 4 * s2 * r2 := by
    simp only [eta_minus_eta_plus_delta_shift]; linear_combination e2 + 2 * r2 * f2
  have d3 : ∀ {i r}, δ' (neg_u_ratio u i) = δ (neg_u_ratio u i) + φ * E (neg_u_ratio u i) + 2 * neg_u_ratio u i * r →
      δ' (neg_u_ratio u i) / neg_u_ratio u i = δ (neg_u_ratio u i) / neg_u_ratio u i + φ * difference_of_coordinate_projections E u i 3 + 2 * r := fun {i r} e => by
    have := h.tofour_element_configuration.permuted_u_nonzero i
    rw [e, h.tofour_element_configuration.eval_permuted_u_factorization]; field_simp
  have derivative_of_twist_at_zero : expression_valuation_geometric_conditions_3 E u θ η δ' / cross_diff_1_2 E u = expression_valuation_geometric_conditions_3 E u θ η δ / cross_diff_1_2 E u + φ +
      4 * (difference_of_coordinate_projections E u 1 3 * s2 * r2 - difference_of_coordinate_projections E u 2 3 * s1 * r1) * (cross_diff_1_2 E u)⁻¹ := by
    field_simp
    simp only [expression_valuation_geometric_conditions_3, d1, d2, cross_diff_1_2, single_element]; ring
  have lie_algebra_map_abbrev : lambda_squared_times_ratio E u θ η δ' = lambda_squared_times_ratio E u θ η δ + 2 * entries_in_ring_of_integers E u * sum_three_permuted_u_equals_one * cross_diff_1_2 E u - 4 * s1 * r1 * single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 2 3) +
      4 * s2 * r2 * single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 1 3) := by simp only [lambda_squared_times_ratio, e0, d1, d2, cross_diff_1_2, single_element]; ring
  refine ⟨le_of_log_le_log (r := zmod4_eval_ring_hom - 2 * (difference_of_coordinate_projections E u 1 3 * s2 * r2 - difference_of_coordinate_projections E u 2 3 * s1 * r1) * (cross_diff_1_2 E u)⁻¹ * difference_of_coordinate_projections E u 1 3) (by vr)
    (by simp only [finsupp_zmod_p_pow, d3 bounded_rational_projection_from_linear_map, derivative_of_twist_at_zero]; ring), le_of_log_le_log (r := x ^ 3 * s0 * cross_diff_1_2 E u * (sum_three_permuted_u_equals_one + real_inequality_convexity * 7⁻¹) - s1 * r1 *
      (x ^ 7 * (single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 2 3) - difference_of_coordinate_projections E u 2 3 * entries_in_ring_of_integers E u * difference_of_coordinate_projections E u 0 3 / 7)) + s2 * r2 *
      (x ^ 7 * (single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 1 3) - difference_of_coordinate_projections E u 1 3 * entries_in_ring_of_integers E u * difference_of_coordinate_projections E u 0 3 / 7))) (by vr) ?_, ?_, ?_⟩
  · simp only [expression_valuation_geometric_conditions_5, finsupp_zmod_p_pow, d3 ratio_bilinear_derivation_difference, derivative_of_twist_at_zero, lie_algebra_map_abbrev]
    linear_combination 2 * x ^ 3 * cross_diff_1_2 E u * (sum_three_permuted_u_equals_one + real_inequality_convexity * 7⁻¹) * pair_zero_eq_encode_decode_state - 4 / 7 * x ^ 7 * entries_in_ring_of_integers E u * difference_of_coordinate_projections E u 0 3 *
      (difference_of_coordinate_projections E u 1 3 * s2 * r2 - difference_of_coordinate_projections E u 2 3 * s1 * r1) * mul_inv_cancel₀ M0
  · rintro rfl
    refine le_of_log_le_log (r := s0 * sum_three_permuted_u_equals_one * cross_diff_1_2 E u - s1 * r1 *
      (1 ^ 7 * (single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 2 3) - difference_of_coordinate_projections E u 2 3 * entries_in_ring_of_integers E u * difference_of_coordinate_projections E u 0 3 / 7)) + s2 * r2 *
      (1 ^ 7 * (single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 1 3) - difference_of_coordinate_projections E u 1 3 * entries_in_ring_of_integers E u * difference_of_coordinate_projections E u 0 3 / 7)) + 7⁻¹ * (2 * s0) *
      (2 * s0 + difference_of_coordinate_projections E u 1 3 - difference_of_coordinate_projections E u 2 3) * (difference_of_coordinate_projections E u 1 3 * s2 * r2 - difference_of_coordinate_projections E u 2 3 * s1 * r1)) (by vr) ?_
    rw [lie_algebra_map_abbrev, ← pair_zero_eq_encode_decode_state]
    have : difference_of_coordinate_projections E u 0 3 = entries_in_ring_of_integers E u + difference_of_coordinate_projections E u 1 3 - difference_of_coordinate_projections E u 2 3 := by rw [entries_in_ring_of_integers]; ring
    linear_combination 2 * sum_three_permuted_u_equals_one * cross_diff_1_2 E u * pair_zero_eq_encode_decode_state + 4 / 7 * entries_in_ring_of_integers E u * (difference_of_coordinate_projections E u 1 3 * s2 * r2 - difference_of_coordinate_projections E u 2 3 * s1 * r1) * this
  · rw [show majorant_and_smoothness E u δ' - majorant_and_smoothness E u δ = 2 * (real_inequality_convexity * difference_of_coordinate_projections E u 1 3 - difference_of_coordinate_projections E u 0 3 * zmod4_eval_ring_hom) by simp only [majorant_and_smoothness, d3 ratio_bilinear_derivation_difference, d3 bounded_rational_projection_from_linear_map]; ring, map_mul]
    exact mul_le_mul' le_rfl (w.map_sub_le (le_max_of_le_left (show _ ∈ w.valuationSubring by vr))
      (le_max_of_le_right (le_of_log_le_log (by assumption) rfl)))
end main_hypothesis_structure_valuation_geometric_conditions_2
theorem main_hypothesis_structure_valuation_geometric_conditions_2.approximation_error_bound_under_permutation [CharZero F] (h : main_hypothesis_structure_valuation_geometric_conditions_2 E u θ η w 1) (hz : w (1 ^ 7 * test_polynomial E u θ) ≤ w 8) (ap : approximation_sequence 2 w δ) (m : Fin 4) :
    w (lambda_squared_times_ratio E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) δ - lambda_squared_times_ratio E u θ η δ) ≤ w 4 := by
  have poly_grade : w (entries_in_ring_of_integers E u) ≤ w 2 := by simpa using h.poly_grade
  have := h.seven_inverse_in_valuation_subring
  have unit_submodule : difference_of_coordinate_projections E u 1 3 ∈ w.valuationSubring := h.g13_has_valuation_one.le
  have unit_submodule_one : difference_of_coordinate_projections E u 2 3 ∈ w.valuationSubring := h.g23_has_valuation_one.le
  have monomial_order_type : cross_diff_1_2 E u ∈ w.valuationSubring := (h.gram_determinant_properties hz).le
  have isomorphism_property_O : entries_in_ring_of_integers E u ∈ w.valuationSubring := poly_grade.trans h.two.le
  have n : ∀ {y}, y ∈ w.valuationSubring → 1 ^ 7 * (single_element E (entries_in_ring_of_integers E u) y - y * entries_in_ring_of_integers E u * difference_of_coordinate_projections E u 0 3 / 7) ∈ w.valuationSubring →
      single_element E (entries_in_ring_of_integers E u) y ∈ w.valuationSubring := fun {y} a b => by
    have : y * entries_in_ring_of_integers E u * (entries_in_ring_of_integers E u + difference_of_coordinate_projections E u 1 3 - difference_of_coordinate_projections E u 2 3) * 7⁻¹ ∈ w.valuationSubring := by vr
    convert add_mem b this using 1
    simp only [entries_in_ring_of_integers]; ring
  have n1 := n unit_submodule (h.valuation_subring_matrix_transfer hz).1
  have norm_of_two_eq_half := n unit_submodule_one (h.valuation_subring_matrix_transfer hz).2
  have q_bracket_bound := w.map_sub_le poly_grade h.p2
  have pm_identity := w.map_add_le q_bracket_bound h.p1
  have ev_negation_identity := w.map_sub_le pm_identity h.p2
  obtain ⟨r1, _, e1⟩ := delta_sub_mod_valuation_subring ap poly_grade h.p2
  obtain ⟨r2, _, e2⟩ := delta_add_mod_valuation_subring ap q_bracket_bound h.p1
  obtain ⟨real_inequality_convexity, _, ratio_bilinear_derivation_difference⟩ := delta_sub_mod_valuation_subring ap pm_identity h.p2
  obtain ⟨zmod4_eval_ring_hom, _, bounded_rational_projection_from_linear_map⟩ := delta_neg_mod_valuation_subring ap poly_grade
  obtain ⟨etale_lifting_2, _, bounded_height_and_index_main_implication⟩ := delta_neg_mod_valuation_subring ap h.p1
  obtain ⟨invariant_poly_extension, _, nonzero_weight_existence_main_implication_chains_2⟩ := delta_neg_mod_valuation_subring ap h.p2
  obtain ⟨valuation_growth_bound, _, h_weight_3⟩ := delta_neg_mod_valuation_subring ap q_bracket_bound
  obtain ⟨jacobian_wronskian_descent_2, _, opaque_ten_hypothesis_implication_chain⟩ := delta_neg_mod_valuation_subring ap ev_negation_identity
  have sc_nnreal := h.sc_nnreal
  have cylinder_indicator : η 0 = η 1 + η 3 - η 2 := by linear_combination h.cylinder_indicator
  have key : ∀ (m : Fin 4) (g p q r : F), r ∈ w.valuationSubring → entries_in_ring_of_integers E (permute_fin4 m u) = g → difference_minus_theta_gap E (permute_fin4 m u) (permute_fin4 m θ) 1 3 = p →
      difference_minus_theta_gap E (permute_fin4 m u) (permute_fin4 m θ) 2 3 = q → δ g * cross_diff_1_2 E (permute_fin4 m u) - (permute_fin4 m η 1 - permute_fin4 m η 3 + δ p) * single_element E g (difference_of_coordinate_projections E (permute_fin4 m u) 2 3) +
        (permute_fin4 m η 2 - permute_fin4 m η 3 + δ q) * single_element E g (difference_of_coordinate_projections E (permute_fin4 m u) 1 3) - lambda_squared_times_ratio E u θ η δ = 4 * r →
      w (lambda_squared_times_ratio E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) δ - lambda_squared_times_ratio E u θ η δ) ≤ w 4 := by
    rintro m _ _ _ r hr rfl rfl rfl e
    exact le_of_log_le_log hr e
  revert m
  refine all_four_holds (by simp [permute_fin4]) ?_ ?_ ?_
  · refine key 1 (-entries_in_ring_of_integers E u) (entries_in_ring_of_integers E u - difference_minus_theta_gap E u θ 2 3 + difference_minus_theta_gap E u θ 1 3 - difference_minus_theta_gap E u θ 2 3) (-difference_minus_theta_gap E u θ 2 3)
      (-(zmod4_eval_ring_hom * (cross_diff_1_2 E u + single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 2 3))) - (r1 + r2 + real_inequality_convexity) * single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 2 3) -
        invariant_poly_extension * (single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 1 3) - 2 * single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 2 3))) (by vr)
      (by simp only [valuation_geometric_conditions.permute_fin4, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, entries_in_ring_of_integers, difference_of_coordinate_projections]; ring) (by simp only [valuation_geometric_conditions.permute_fin4, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, entries_in_ring_of_integers, difference_minus_theta_gap, difference_of_coordinate_projections]; linear_combination -sc_nnreal) (by simp only [valuation_geometric_conditions.permute_fin4, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, difference_minus_theta_gap, difference_of_coordinate_projections]; ring) ?_
    rw [bounded_rational_projection_from_linear_map, ratio_bilinear_derivation_difference, e2, e1, nonzero_weight_existence_main_implication_chains_2, lambda_squared_times_ratio, eta_minus_eta_plus_delta_shift, eta_minus_eta_plus_delta_shift]
    generalize δ (entries_in_ring_of_integers E u) = d0, δ (difference_minus_theta_gap E u θ 1 3) = d1, δ (difference_minus_theta_gap E u θ 2 3) = d2
    simp only [valuation_geometric_conditions.permute_fin4, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, cross_diff_1_2, single_element, entries_in_ring_of_integers, difference_of_coordinate_projections, cylinder_indicator, map_sub, map_add, map_neg]; ring
  · refine key 2 (entries_in_ring_of_integers E u) (-difference_minus_theta_gap E u θ 1 3) (entries_in_ring_of_integers E u - difference_minus_theta_gap E u θ 2 3)
      (etale_lifting_2 * single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 2 3) - r1 * single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 1 3)) (by vr)
      (by simp only [valuation_geometric_conditions.permute_fin4, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, entries_in_ring_of_integers, difference_of_coordinate_projections]; ring) (by simp only [valuation_geometric_conditions.permute_fin4, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, difference_minus_theta_gap, difference_of_coordinate_projections]; ring) (by simp only [valuation_geometric_conditions.permute_fin4, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, entries_in_ring_of_integers, difference_minus_theta_gap, difference_of_coordinate_projections]; linear_combination -sc_nnreal) ?_
    rw [bounded_height_and_index_main_implication, e1, lambda_squared_times_ratio, eta_minus_eta_plus_delta_shift, eta_minus_eta_plus_delta_shift]
    generalize δ (entries_in_ring_of_integers E u) = d0, δ (difference_minus_theta_gap E u θ 1 3) = d1, δ (difference_minus_theta_gap E u θ 2 3) = d2
    simp only [valuation_geometric_conditions.permute_fin4, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, cross_diff_1_2, single_element, entries_in_ring_of_integers, difference_of_coordinate_projections, cylinder_indicator, map_sub, map_add, map_neg]; ring
  · refine key 3 (-entries_in_ring_of_integers E u) (-(entries_in_ring_of_integers E u - difference_minus_theta_gap E u θ 2 3 + difference_minus_theta_gap E u θ 1 3 - difference_minus_theta_gap E u θ 2 3)) (-(entries_in_ring_of_integers E u - difference_minus_theta_gap E u θ 2 3))
      (zmod4_eval_ring_hom * (single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 2 3) - single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 1 3) - cross_diff_1_2 E u) +
        (jacobian_wronskian_descent_2 - r1 - r2 - real_inequality_convexity) * single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 2 3) +
        (valuation_growth_bound - r1) * (single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 1 3) - 2 * single_element E (entries_in_ring_of_integers E u) (difference_of_coordinate_projections E u 2 3))) (by vr)
      (by simp only [valuation_geometric_conditions.permute_fin4, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, entries_in_ring_of_integers, difference_of_coordinate_projections]; ring) (by simp only [valuation_geometric_conditions.permute_fin4, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, entries_in_ring_of_integers, difference_minus_theta_gap, difference_of_coordinate_projections]; linear_combination sc_nnreal)
      (by simp only [valuation_geometric_conditions.permute_fin4, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, entries_in_ring_of_integers, difference_minus_theta_gap, difference_of_coordinate_projections]; linear_combination sc_nnreal) ?_
    rw [bounded_rational_projection_from_linear_map, opaque_ten_hypothesis_implication_chain, h_weight_3, ratio_bilinear_derivation_difference, e2, e1, lambda_squared_times_ratio, eta_minus_eta_plus_delta_shift, eta_minus_eta_plus_delta_shift]
    generalize δ (entries_in_ring_of_integers E u) = d0, δ (difference_minus_theta_gap E u θ 1 3) = d1, δ (difference_minus_theta_gap E u θ 2 3) = d2
    simp only [valuation_geometric_conditions.permute_fin4, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, cross_diff_1_2, single_element, entries_in_ring_of_integers, difference_of_coordinate_projections, cylinder_indicator, map_sub, map_add, map_neg]; ring

end bounded_height_framework.valuation_geometric_conditions
