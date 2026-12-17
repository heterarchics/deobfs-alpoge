import Proofs.valuation_bounded_power

namespace bounded_height_framework.valuation_derivation_core
open bounded_height_framework.derivation_valuation_complex

namespace valuation_structure_valuation_derivation_core
variable {κ : Type} [Field κ] {G : valuation_structure_valuation_derivation_core κ} {t S x : κ} {k : ℕ}

theorem max_valuation_equality (a : Γ) : max 1 (a ^ 2) = max 1 a ^ 2 := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, max_eq_left (pow_le_one' h 2), one_pow]
  · rw [max_eq_right h, max_eq_right (one_le_pow_of_one_le' h 2)]

theorem hom_t_iff_hom_S_double (hS : S ^ 2 = t) : G.H t k x ↔ G.H S (2 * k) x := by
  have e : ∀ d, max 1 (G.v d t) ^ k = max 1 (G.v d S) ^ (2 * k) := fun d => by
    rw [← hS, map_pow, max_valuation_equality, pow_mul]
  exact ⟨fun h d => by rw [← e d]; exact h d, fun h d => by rw [e d]; exact h d⟩

theorem S_not_in_center_if_t_not (ht : t ∉ G.C) (hS : S ^ 2 = t) : S ∉ G.C := fun h => ht (by rw [← hS]; exact G.C.pow_mem h 2)

theorem decompose_element_at_S (ht : t ∉ G.C) (hS : S ^ 2 = t) {g α β : κ} (hα : G.H t 1 α) (hβ : G.H t 1 β)
    (e : g ^ 2 = t ^ 3 * α + β) :
    ∃ ν ν', G.H S 1 ν ∧ G.H S 1 ν' ∧ α = ν ^ 2 ∧ β = ν' ^ 2 ∧ g = S ^ 3 * ν + ν' :=
  split (S_not_in_center_if_t_not ht hS) ((hom_t_iff_hom_S_double hS).1 hα) ((hom_t_iff_hom_S_double hS).1 hβ) (by rw [e, ← hS]; ring)

theorem decompose_quartic_identity (ht : t ∉ G.C) (hS : S ^ 2 = t) {q m y y' : κ} (hq : G.H t 2 q) (hm : m ∈ G.C)
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : (q + m * t) ^ 4 * t = t ^ 7 * y + y') :
    ∃ ν ν', G.H S 1 ν ∧ G.H S 1 ν' ∧ q = m * t + S ^ 3 * ν + ν' := by
  have hg : G.H t 2 (q + m * t) := (hq.add ((H.case_analysis_map hm).mul H.twentieth_root_of_J)).mono (by norm_num)
  obtain ⟨α, β, hα, hβ, -, -, e1⟩ := height_2_decomposition ht hg hy hy' e
  obtain ⟨ν, ν', h1, h2, -, -, e2⟩ := decompose_element_at_S ht hS hα hβ e1
  exact ⟨ν, ν', h1, h2, by linear_combination e2 - m * t * G.two⟩

theorem reduce_polynomial_identity_to_S (hS : S ^ 2 = t) {q₁ q₂ m1 max_val_second_pair a1 g23_has_valuation_one a2 product_le_exponential valuation_ratio_condition_valuation_dependent_determinant Y inverse_branch_def : κ} (h1 : G.H S 1 a1) (h_coeff_eq_9 : G.H S 1 g23_has_valuation_one)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 product_le_exponential) (c1 : m1 ∈ G.C) (c2 : max_val_second_pair ∈ G.C) (sigma_embedding_s_component : valuation_ratio_condition_valuation_dependent_determinant ∈ G.C)
    (hY : G.H t 3 Y) (hY' : G.H t 3 inverse_branch_def)
    (e1 : q₁ = m1 * S ^ 2 + S ^ 3 * a1 + g23_has_valuation_one) (e2 : q₂ = max_val_second_pair * S ^ 2 + S ^ 3 * a2 + product_le_exponential)
    (e : t * (valuation_ratio_condition_valuation_dependent_determinant * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + inverse_branch_def) :
    ∃ n1 ∈ G.C, ∃ norm_of_two_eq_half ∈ G.C, valuation_ratio_condition_valuation_dependent_determinant * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + g23_has_valuation_one + max_val_second_pair * S ^ 6 + S ^ 7 * a2 + S ^ 4 * product_le_exponential +
      S ^ 4 * g23_has_valuation_one ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + norm_of_two_eq_half := by
  have variable_inl_shifted : G.H S 6 Y := (hom_t_iff_hom_S_double hS).1 hY
  have h_inverse_branch_def : G.H S 6 inverse_branch_def := (hom_t_iff_hom_S_double hS).1 hY'
  subst hS e1 e2
  obtain ⟨P, hP⟩ : ∃ P, P = valuation_ratio_condition_valuation_dependent_determinant * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + g23_has_valuation_one + max_val_second_pair * S ^ 6 + S ^ 7 * a2 + S ^ 4 * product_le_exponential +
      S ^ 4 * g23_has_valuation_one ^ 2 + S ^ 2 * a2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Y + m1 ^ 2 + S ^ 2 * a1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = inverse_branch_def + max_val_second_pair ^ 2 * S ^ 6 + S ^ 2 * product_le_exponential ^ 2 := ⟨_, rfl⟩
  have seq_E2_toM : G.H S 8 P := by rw [hP]; hh
  have prob_ind_bounds : G.H S 6 U := by rw [hU]; hh
  have g_in_v : G.H S 6 V := by rw [hV]; hh
  have key : S ^ 14 * U = S ^ 6 * P + V := by
    rw [hU, hV, hP]
    linear_combination -e + (S ^ 16 * a1 ^ 2 + S ^ 15 * a1 * m1 + S ^ 14 * m1 ^ 2 + S ^ 13 * a1 * g23_has_valuation_one + S ^ 12 * g23_has_valuation_one * m1 + S ^ 7 * a2 * max_val_second_pair + S ^ 5 * a2 * product_le_exponential + S ^ 4 * product_le_exponential * max_val_second_pair - inverse_branch_def) * G.two
  have hn1 : U ∈ G.C := (Top_H_cancel (n := 14) (j := 0) (Top_t_pow_t 14) prob_ind_bounds (by hh) key.symm).toC
  have eval_at_point_derivation_wronskian_galois_invariance : V = S ^ 6 * (P + S ^ 8 * U) := by linear_combination -key - S ^ 6 * P * G.two
  have q_is_unit : G.H S 8 (P + S ^ 8 * U) := (seq_E2_toM.add ((H.twentieth_root_of_J.pow 8).mul (H.case_analysis_map hn1))).mono (by norm_num)
  have hn2 : P + S ^ 8 * U ∈ G.C := (Top_H_cancel (n := 6) (j := 0) (Top_t_pow_t 6) q_is_unit g_in_v eval_at_point_derivation_wronskian_galois_invariance).toC
  exact ⟨U, hn1, P + S ^ 8 * U, hn2, by rw [← hP]; linear_combination -(U * S ^ 8) * G.two⟩

theorem compare_coefficients_S8_identity (ht : S ∉ G.C) {m1 max_val_second_pair a1 g23_has_valuation_one a2 product_le_exponential valuation_ratio_condition_valuation_dependent_determinant n1 norm_of_two_eq_half : κ} (h1 : G.H S 1 a1) (h_coeff_eq_9 : G.H S 1 g23_has_valuation_one)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 product_le_exponential) (c1 : m1 ∈ G.C) (c2 : max_val_second_pair ∈ G.C) (sigma_embedding_s_component : valuation_ratio_condition_valuation_dependent_determinant ∈ G.C)
    (d1 : n1 ∈ G.C) (d2 : norm_of_two_eq_half ∈ G.C)
    (e : valuation_ratio_condition_valuation_dependent_determinant * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + g23_has_valuation_one + max_val_second_pair * S ^ 6 + S ^ 7 * a2 + S ^ 4 * product_le_exponential +
      S ^ 4 * g23_has_valuation_one ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + norm_of_two_eq_half) :
    g23_has_valuation_one = norm_of_two_eq_half ∧ a2 = n1 * S ∧ m1 = 0 ∧ max_val_second_pair = 0 ∧ ∃ j ∈ G.C, a1 = j * S ∧ product_le_exponential = j + valuation_ratio_condition_valuation_dependent_determinant + n1 ^ 2 + norm_of_two_eq_half ^ 2 := by
  have two := G.two
  obtain ⟨R, hR⟩ : ∃ R, R = valuation_ratio_condition_valuation_dependent_determinant * S ^ 2 + m1 + S * a1 + max_val_second_pair * S ^ 4 + S ^ 5 * a2 + S ^ 2 * product_le_exponential + S ^ 2 * g23_has_valuation_one ^ 2 +
      a2 ^ 2 + n1 * S ^ 6 := ⟨_, rfl⟩
  have seq_E6_toM : G.H S 6 R := by rw [hR]; hh
  have inverse_complexity_factor : g23_has_valuation_one + norm_of_two_eq_half = S ^ 2 * R := by rw [hR]; linear_combination -e + (g23_has_valuation_one - n1 * S ^ 8) * two
  have gb : G.H S 1 (g23_has_valuation_one + norm_of_two_eq_half) := by hh
  have pair_relation_def := zero_2 ht (Top_t_pow_t 2) seq_E6_toM gb inverse_complexity_factor (by norm_num)
  have hb1 : g23_has_valuation_one = norm_of_two_eq_half := by linear_combination inverse_complexity_factor + S ^ 2 * pair_relation_def - norm_of_two_eq_half * two
  have truncated_expansion : valuation_ratio_condition_valuation_dependent_determinant * S ^ 2 + m1 + S * a1 + max_val_second_pair * S ^ 4 + S ^ 5 * a2 + S ^ 2 * product_le_exponential + S ^ 2 * norm_of_two_eq_half ^ 2 + a2 ^ 2 +
      n1 * S ^ 6 = 0 := by rw [← hb1, ← hR]; exact pair_relation_def
  obtain ⟨g, hg⟩ : ∃ g, g = a2 + n1 * S := ⟨_, rfl⟩
  have h_first_component_7 : G.H S 1 g := by rw [hg]; hh
  have e2 : valuation_ratio_condition_valuation_dependent_determinant * S ^ 2 + m1 + S * a1 + max_val_second_pair * S ^ 4 + S ^ 2 * product_le_exponential + S ^ 2 * norm_of_two_eq_half ^ 2 + g ^ 2 + n1 ^ 2 * S ^ 2 =
      S ^ 5 * g := by
    rw [hg]; linear_combination truncated_expansion + (a2 * n1 * S + n1 ^ 2 * S ^ 2 - S ^ 5 * a2 - n1 * S ^ 6) * two
  have ghs_lower_bound : G.H S 4 (valuation_ratio_condition_valuation_dependent_determinant * S ^ 2 + m1 + S * a1 + max_val_second_pair * S ^ 4 + S ^ 2 * product_le_exponential + S ^ 2 * norm_of_two_eq_half ^ 2 + g ^ 2 +
      n1 ^ 2 * S ^ 2) := by hh
  have permuted_u_nonzero := zero_2 ht (Top_t_pow_t 5) h_first_component_7 ghs_lower_bound e2 (by norm_num)
  have main_implication_one_holds_number_theoretic_transfer : a2 = n1 * S := by linear_combination -hg + permuted_u_nonzero - n1 * S * two
  have main_vanishing_theorem_polynomial_vanishing_conditions : valuation_ratio_condition_valuation_dependent_determinant * S ^ 2 + m1 + S * a1 + max_val_second_pair * S ^ 4 + S ^ 2 * product_le_exponential + S ^ 2 * norm_of_two_eq_half ^ 2 + n1 ^ 2 * S ^ 2 = 0 := by
    linear_combination e2 + (S ^ 5 - g) * permuted_u_nonzero
  obtain ⟨X, hX⟩ : ∃ X, X = a1 + max_val_second_pair * S ^ 3 + S * (valuation_ratio_condition_valuation_dependent_determinant + product_le_exponential + norm_of_two_eq_half ^ 2 + n1 ^ 2) := ⟨_, rfl⟩
  have variable_inl : G.H S 4 X := by rw [hX]; hh
  have ratio_bilinear_derivation_difference : m1 = S * X := by
    rw [hX]; linear_combination main_vanishing_theorem_polynomial_vanishing_conditions - (S * a1 + max_val_second_pair * S ^ 4 + S ^ 2 * (valuation_ratio_condition_valuation_dependent_determinant + product_le_exponential + norm_of_two_eq_half ^ 2 + n1 ^ 2)) * two
  obtain ⟨hm1, lam_sq_over_56⟩ := zero' ht c1 variable_inl ratio_bilinear_derivation_difference
  obtain ⟨Z, h_diff_on_ball⟩ : ∃ Z, Z = max_val_second_pair * S ^ 2 + valuation_ratio_condition_valuation_dependent_determinant + product_le_exponential + norm_of_two_eq_half ^ 2 + n1 ^ 2 := ⟨_, rfl⟩
  have seq_toM : G.H S 2 Z := by rw [h_diff_on_ball]; hh
  have eZ : a1 = S ^ 1 * Z := by
    rw [h_diff_on_ball]; linear_combination lam_sq_over_56 - hX - (max_val_second_pair * S ^ 3 + S * (valuation_ratio_condition_valuation_dependent_determinant + product_le_exponential + norm_of_two_eq_half ^ 2 + n1 ^ 2)) * two
  have morphism_evaluation_at_points : Z ∈ G.C := (Top_H_cancel (n := 1) (j := 0) (Top_t_pow_t 1) seq_toM h1 eZ).toC
  have h_finset_exists : Z + valuation_ratio_condition_valuation_dependent_determinant + product_le_exponential + norm_of_two_eq_half ^ 2 + n1 ^ 2 = S ^ 2 * max_val_second_pair := by
    linear_combination h_diff_on_ball + (valuation_ratio_condition_valuation_dependent_determinant + product_le_exponential + norm_of_two_eq_half ^ 2 + n1 ^ 2) * two
  have inverse_and_lift_in_subring : G.H S 1 (Z + valuation_ratio_condition_valuation_dependent_determinant + product_le_exponential + norm_of_two_eq_half ^ 2 + n1 ^ 2) :=
    ((((H.case_analysis_map morphism_evaluation_at_points).add (H.case_analysis_map sigma_embedding_s_component)).add h2').add ((H.case_analysis_map d2).pow 2) |>.add ((H.case_analysis_map d1).pow 2)).mono (by norm_num)
  have exponential_inverse_for_level_two := zero_2 ht (Top_t_pow_t 2) (H.case_analysis_map c2) inverse_and_lift_in_subring h_finset_exists (by norm_num)
  exact ⟨hb1, main_implication_one_holds_number_theoretic_transfer, hm1, exponential_inverse_for_level_two, Z, morphism_evaluation_at_points, by linear_combination eZ,
    by linear_combination -h_diff_on_ball - S ^ 2 * exponential_inverse_for_level_two - (valuation_ratio_condition_valuation_dependent_determinant + n1 ^ 2 + norm_of_two_eq_half ^ 2) * two⟩

theorem decompose_q_mod_t_squared (ht : t ∉ G.C) (hS : S ^ 2 = t) {q₁ q₂ m1 max_val_second_pair valuation_ratio_condition_valuation_dependent_determinant y₁ tensor_compat_var y₂ y₂' Y inverse_branch_def : κ}
    (hq₁ : G.H t 2 q₁) (hq₂ : G.H t 2 q₂) (c1 : m1 ∈ G.C) (c2 : max_val_second_pair ∈ G.C) (sigma_embedding_s_component : valuation_ratio_condition_valuation_dependent_determinant ∈ G.C)
    (g₁ : G.H t 3 y₁) (g₁' : G.H t 3 tensor_compat_var) (g₂ : G.H t 3 y₂) (g₂' : G.H t 3 y₂') (hY : G.H t 3 Y) (hY' : G.H t 3 inverse_branch_def)
    (b₁ : (q₁ + m1 * t) ^ 4 * t = t ^ 7 * y₁ + tensor_compat_var) (b₂ : (q₂ + max_val_second_pair * t) ^ 4 * t = t ^ 7 * y₂ + y₂')
    (e : t * (valuation_ratio_condition_valuation_dependent_determinant * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + inverse_branch_def) :
    ∃ j ∈ G.C, ∃ j' ∈ G.C, ∃ n1 ∈ G.C, ∃ norm_of_two_eq_half ∈ G.C, q₁ = j * t ^ 2 + norm_of_two_eq_half ∧ q₂ = n1 * t ^ 2 + j' := by
  obtain ⟨a1, g23_has_valuation_one, h1, h_coeff_eq_9, e1⟩ := decompose_quartic_identity ht hS hq₁ c1 g₁ g₁' b₁
  obtain ⟨a2, product_le_exponential, h2, h2', e2⟩ := decompose_quartic_identity ht hS hq₂ c2 g₂ g₂' b₂
  rw [← hS] at e1 e2
  obtain ⟨n1, d1, norm_of_two_eq_half, d2, E⟩ := reduce_polynomial_identity_to_S hS h1 h_coeff_eq_9 h2 h2' c1 c2 sigma_embedding_s_component hY hY' e1 e2 e
  obtain ⟨hb1, main_implication_one_holds_number_theoretic_transfer, hm1, exponential_inverse_for_level_two, j, hj, imaginary_part_inequality, hb2⟩ := compare_coefficients_S8_identity (S_not_in_center_if_t_not ht hS) h1 h_coeff_eq_9 h2 h2' c1 c2 sigma_embedding_s_component d1 d2 E
  refine ⟨j, hj, j + valuation_ratio_condition_valuation_dependent_determinant + n1 ^ 2 + norm_of_two_eq_half ^ 2, ?_, n1, d1, norm_of_two_eq_half, d2, ?_, ?_⟩
  · exact G.C.add_mem (G.C.add_mem (G.C.add_mem hj sigma_embedding_s_component) (G.C.pow_mem d1 2)) (G.C.pow_mem d2 2)
  · rw [e1, ← hS, hm1, imaginary_part_inequality, hb1]; ring
  · rw [e2, ← hS, exponential_inverse_for_level_two, main_implication_one_holds_number_theoretic_transfer, hb2]; ring
end valuation_structure_valuation_derivation_core

end bounded_height_framework.valuation_derivation_core
