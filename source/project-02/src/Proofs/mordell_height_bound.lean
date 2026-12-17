import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

theorem discriminant_log_nonneg_mordell_heights_and_laurent_derivatives (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

theorem height_bound_inequality_mordell_heights_and_laurent_derivatives {b b' c L h H d r : ℝ} (hb' : 0 ≤ b') (hb1 : b' < 1)
    (h_place_height_2 : b ≤ b') (hL : 0 ≤ L) (h_theta_3 : L ≤ (2 * d - 2) * h + d ^ 2) (moller_column_decomposition : 1 ≤ d) (hdr : d ≤ r)
    (hr : 2 ≤ r) (hh : 0 ≤ h) (v_le_bound_expr : (2 * r - 2) * h ≤ b * L + c) (r_exists : r * h = d * H)
    (hH : 0 ≤ H) : (1 - b') * H ≤ r * (r ^ 2 + |c|) := by
  have h1 : b * L ≤ b' * L := mul_le_mul_of_nonneg_right h_place_height_2 hL
  have h2 : (2 * d - 2) * h ≤ (2 * r - 2) * h := mul_le_mul_of_nonneg_right (by linarith) hh
  have h3 : d ^ 2 ≤ r ^ 2 := by nlinarith
  have h4 : b' * L ≤ b' * ((2 * r - 2) * h + r ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hb'
  have h5 : (1 - b') * ((2 * r - 2) * h) ≤ r ^ 2 + |c| := by
    have : b' * r ^ 2 ≤ r ^ 2 := by nlinarith
    have := le_abs_self c
    nlinarith
  have reduction_coordinate_height_dichotomy : H ≤ r * h := by rw [r_exists]; nlinarith
  have h7 : r * h ≤ (2 * r - 2) * h * r := by nlinarith
  have hpos : 0 ≤ 1 - b' := by linarith
  calc (1 - b') * H ≤ (1 - b') * (r * h) := mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy hpos
    _ ≤ (1 - b') * ((2 * r - 2) * h * r) := mul_le_mul_of_nonneg_left h7 hpos
    _ = r * ((1 - b') * ((2 * r - 2) * h)) := by ring
    _ ≤ r * (r ^ 2 + |c|) := mul_le_mul_of_nonneg_left h5 (by linarith)

theorem no_solution_dim2 (fix : number_field_height_discriminant) (block_to_move_alt : ratio_set_condition) (h_unbounded_cubic : unbounded_height_cubic)
    (galois_ratio_value : coprime_pair_height_bounds) (and_subspace_intersection_trivial : factorial_bounds_and_discriminant_height) (exists_homogeneous_poly_eval_fourth_power : quadratic_discriminant_bound_mordell_heights_and_laurent_derivatives) {a b B : ℝ} (hb : b < 1) :
    ¬ bounded_degree_bound_property_mordell_heights_and_laurent_derivatives 2 2 a b B := by
  intro hF
  obtain ⟨c, hc⟩ := fix 1 2 (X ^ 6 - 2) 6 a b B (by norm_num) block_to_move_alt.1 hF
  have h_basis_prop : 0 ≤ max b 0 := le_max_right _ _
  have max_b0_lt_one : max b 0 < 1 := max_lt hb one_pos
  have h_place_height_2 : b ≤ max b 0 := le_max_left _ _
  obtain ⟨⟨u, v, cons_le_sum_pairs, frame_derivative_formula, hsq, hM⟩, -⟩ := h_unbounded_cubic ((3 + 2 * |c|) / (1 - max b 0))
  obtain ⟨F, residue_field_alg_inst, iN, θ, hθ, hgen, total_coeff_degree, hh⟩ := galois_ratio_value u 2 two_pos
  have h_boolean_weight : (v : F) ≠ 0 := by exact_mod_cast cons_le_sum_pairs
  have heq : (v : F) ^ 2 = aeval θ (X ^ 6 - 2 : ℤ[X]) := by
    have reduction_coordinate_height_dichotomy : θ ^ 6 = (u : F) ^ 3 := by rw [← hθ]; ring
    have h_val_pos := congrArg (fun q : ℚ => (q : F)) frame_derivative_formula
    push_cast at h_val_pos
    rw [map_sub, map_pow, aeval_X, map_ofNat, reduction_coordinate_height_dichotomy, h_val_pos]
  have key := hc F θ v total_coeff_degree h_boolean_weight heq
  have hL := discriminant_log_nonneg_mordell_heights_and_laurent_derivatives F
  have moller_column_decomposition : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hc' := le_abs_self c
  have hc0 := abs_nonneg c
  have hpos : 0 < 1 - max b 0 := by linarith
  have hM' : 3 + 2 * |c| ≤ (1 - max b 0) * logHeight₁ u := by
    rw [div_le_iff₀ hpos] at hM; linarith
  have hu0 : 0 ≤ logHeight₁ u := zero_le_logHeight₁ u
  have hbL : b * Real.log |(NumberField.discr F : ℝ)| ≤
      max b 0 * Real.log |(NumberField.discr F : ℝ)| := mul_le_mul_of_nonneg_right h_place_height_2 hL
  simp only [Nat.cast_one, one_mul] at key
  rcases (by omega : finrank ℚ F = 1 ∨ finrank ℚ F = 2) with hd | hd
  · have hD := and_subspace_intersection_trivial F θ hgen
    rw [hd] at hD hh
    have hD' : Real.log |(NumberField.discr F : ℝ)| ≤ 1 := by
      have h' := hD
      simp only [Nat.cast_one, mul_one, sub_self, zero_mul, zero_add, one_pow] at h'
      exact h'
    have hh' : 2 * logHeight₁ θ = logHeight₁ u := by
      have h' := hh; push_cast at h'; linarith
    have : max b 0 * Real.log |(NumberField.discr F : ℝ)| ≤ max b 0 :=
      mul_le_of_le_one_right h_basis_prop hD'
    have : max b 0 * logHeight₁ u ≥ 0 := mul_nonneg h_basis_prop hu0
    nlinarith
  · have hD := exists_homogeneous_poly_eval_fourth_power F θ u hgen hθ hsq hd
    rw [hd] at hh
    have hh' : logHeight₁ θ = logHeight₁ u := by
      have h' := hh; push_cast at h'; linarith
    have : max b 0 * Real.log |(NumberField.discr F : ℝ)| ≤ max b 0 * (logHeight₁ u + 2) :=
      mul_le_mul_of_nonneg_left hD h_basis_prop
    nlinarith

theorem no_solution_general_dim (fix : number_field_height_discriminant) (block_to_move_alt : ratio_set_condition) (h_unbounded_cubic : unbounded_height_cubic)
    (galois_ratio_value : coprime_pair_height_bounds) (and_subspace_intersection_trivial : factorial_bounds_and_discriminant_height) {a b B : ℝ} (hb : b < 1) (r : ℕ) (hr : 2 ≤ r) :
    ¬ bounded_degree_bound_property_mordell_heights_and_laurent_derivatives (2 * r - 1) r a b B := by
  intro hF
  have he : 2 * r - 1 = (2 * r - 2) + 1 := by omega
  rw [he] at hF
  have hG := block_to_move_alt.2 r (by omega)
  rw [he] at hG
  obtain ⟨c, hc⟩ := fix (2 * r - 2) r (specific_quartic_polynomial.comp (X ^ r)) (930 * r) a b B (by omega) hG hF
  have h_basis_prop : 0 ≤ max b 0 := le_max_right _ _
  have max_b0_lt_one : max b 0 < 1 := max_lt hb one_pos
  have h_place_height_2 : b ≤ max b 0 := le_max_left _ _
  obtain ⟨-, z, v, cons_le_sum_pairs, frame_derivative_formula, hM⟩ := h_unbounded_cubic (((r : ℝ) * ((r : ℝ) ^ 2 + |c|) + 1) / (1 - max b 0))
  obtain ⟨F, residue_field_alg_inst, iN, θ, hθ, hgen, total_coeff_degree, hh⟩ := galois_ratio_value z r (by omega)
  have h_boolean_weight : (v : F) ≠ 0 := by exact_mod_cast cons_le_sum_pairs
  have heq : (v : F) ^ 2 = aeval θ (specific_quartic_polynomial.comp (X ^ r)) := by
    rw [aeval_comp, map_pow, aeval_X, hθ, ← eq_ratCast (algebraMap ℚ F) z,
      aeval_algebraMap_apply, ← frame_derivative_formula, map_pow, eq_ratCast]
  have key := hc F θ v total_coeff_degree h_boolean_weight heq
  have hcast : (((2 * r - 2 : ℕ)) : ℝ) = 2 * (r : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at key
  have moller_column_decomposition : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hpos : 0 < 1 - max b 0 := by linarith
  have hM' : (r : ℝ) * ((r : ℝ) ^ 2 + |c|) + 1 ≤ (1 - max b 0) * logHeight₁ z := by
    rw [div_le_iff₀ hpos] at hM; linarith
  have := height_bound_inequality_mordell_heights_and_laurent_derivatives h_basis_prop max_b0_lt_one h_place_height_2 (discriminant_log_nonneg_mordell_heights_and_laurent_derivatives F)
    (and_subspace_intersection_trivial F θ hgen) (by exact_mod_cast moller_column_decomposition) (by exact_mod_cast total_coeff_degree) (by exact_mod_cast hr)
    (zero_le_logHeight₁ θ) key hh (zero_le_logHeight₁ z)
  linarith

theorem main_result_11 : conjunction_of_hypotheses_chain_e := by
  intro fix block_to_move_alt h_unbounded_cubic galois_ratio_value and_subspace_intersection_trivial exists_homogeneous_poly_eval_fourth_power b hb a B
  exact ⟨no_solution_dim2 fix block_to_move_alt h_unbounded_cubic galois_ratio_value and_subspace_intersection_trivial exists_homogeneous_poly_eval_fourth_power hb,
    fun r hr => no_solution_general_dim fix block_to_move_alt h_unbounded_cubic galois_ratio_value and_subspace_intersection_trivial hb r hr⟩

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
