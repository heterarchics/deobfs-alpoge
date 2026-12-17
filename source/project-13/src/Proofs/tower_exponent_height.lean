import Proofs.effective_degree_bound
import Proofs.power_sum_coefficient_bound
import Proofs.vojta_height_bound
import Proofs.geometric_sum_valuation_bounds
import Proofs.shear_polynomial_evaluation
import Proofs.house_height_submultiplicative
import Proofs.two_var_poly_degree
import Proofs.fractional_ideal_norm
import Proofs.witt_vector_shifted_embedding
import Proofs.witt_vector_degree_bound
import Proofs.ghost_component_weight
import Proofs.tower_exponent_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework witt_vector_height_bounds

private def piecewise_bound_function_tower_exponent_height_bounds (q r : ℕ) (h o A J c : ℝ) (x : index_type_algebraic_number_theory_minkowski r) : ℝ :=
  if x = .inl 0 ∨ x = .inl 1 then (h + o) / J
  else if x = .inl 2 then (q * h - A + o) / (r * J)
  else if x = .inl 3 then (A + o) / J else c

private theorem piecewise_bound_composition (q r : ℕ) (h o A J c : ℝ) :
    piecewise_bound_function_tower_exponent_height_bounds q r h o A J c ∘ sum_elim_shifted_fin_embedding r = piecewise_weight_function q r h o A J (fun _ => c) := by
  funext x
  rcases x with i | j
  · fin_cases i <;> simp (config := {decide := true}) [piecewise_bound_function_tower_exponent_height_bounds, piecewise_weight_function, sum_elim_shifted_fin_embedding]
  · simp [piecewise_bound_function_tower_exponent_height_bounds, piecewise_weight_function, sum_elim_shifted_fin_embedding]

private theorem bound_via_scaled_function {r q K : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : index_type_algebraic_number_theory_minkowski r → ℝ}
    (ho : 0 ≤ o)
    (h_o_le_h : o ≤ h) (hA : 0 ≤ A) (h_a_le_bound : A ≤ q * h + o) (j_squared_eq_neg_one : 0 < J) (left_kernel_of_one_minus_eps : 8 * ((K + q + 1) * h) ≤ J)
    (ha : ℓ (.inl 0) ≤ h + o) (hb : ℓ (.inl 1) ≤ h + o) (hβ : r * ℓ (.inl 2) ≤ q * h - A + o)
    (hc : ℓ (.inl 3) ≤ A + o) (cubic_diophantine_bound_for_helper_fn : ∀ x, ℓ x ≤ (K + q + 1) * (h + o)) (x : index_type_algebraic_number_theory_minkowski r) :
    ℓ x ≤ piecewise_bound_function_tower_exponent_height_bounds q r h o A J ((K + q + 1) * (h + o) / J) x * J ∧
      piecewise_bound_function_tower_exponent_height_bounds q r h o A J ((K + q + 1) * (h + o) / J) x ≤ 1 / 4 ∧
      0 ≤ piecewise_bound_function_tower_exponent_height_bounds q r h o A J ((K + q + 1) * (h + o) / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hh : 0 ≤ h := ho.trans h_o_le_h
  have h_choose_q : 0 ≤ q * h := mul_nonneg hq hh
  have h_product_nonneg_2 : 0 ≤ K * h := mul_nonneg hK hh
  have hJ' : 8 * (K * h) + 8 * (q * h) + 8 * h ≤ J := by linarith
  unfold piecewise_bound_function_tower_exponent_height_bounds
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ j_squared_eq_neg_one]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e, le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') j_squared_eq_neg_one.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
      exact hc
    · rw [div_le_iff₀ j_squared_eq_neg_one]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact cubic_diophantine_bound_for_helper_fn x, ?_, by positivity⟩
    rw [div_le_iff₀ j_squared_eq_neg_one]
    have : (K + q + 1) * (h + o) ≤ (K + q + 1) * (2 * h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

theorem main_conclusion_from_hypotheses_tower_exponent_height_bounds {e₀ : ℕ} (he : 1 ≤ e₀) (h_finite_dim : existence_of_subspace_data) (B : ℕ → ℕ) (s : ℕ)
    (coeff_lift_surjective kf : ℕ → ℕ) (q n : ℕ) (hq : 3 ≤ q)
    (h_analytic_at_4 : uniform_existence_property q s coeff_lift_surjective kf) (hB : parametric_property_universal (fun F _ _ ι κ _ _ => nonzero_element_reduction_property F ι κ) e₀
        (coeff_lift_surjective (s_q_t_bound s q n) + 1)
      (max (q_t_bound q n ^ 2 + 11) (coeff_lift_surjective (s_q_t_bound s q n) + 1)) B) :
    homogeneous_polynomial_height_bound_tower_exponent_height_bounds_3 q (1 / (n + 1)) e₀ (effective_degree_bound B s coeff_lift_surjective kf q n) := by
  intro F _ _ G H hG hsq hH hHG a b hb hy h_log_height_bound_2
  by_contra hcon
  unfold effective_degree_bound auxiliary_index_function_composition at h_log_height_bound_2
  obtain ⟨hgk, -, hgk_component, transfer_prop_a, main_conjunction_third_group_holds, total_coeff_degree, norm_inv_two_real_le_one, h_norm_bound_6, h_inv_k_le_h_j⟩ :=
    main_result_v2 s (coeff_lift_surjective (s_q_t_bound s q n)) (kf (s_q_t_bound s q n)) 1 q n le_rfl hq
  set l := s_q_t_bound s q n
  set m := coeff_lift_surjective l
  set κ := kf l
  set r := q_t_bound q n
  set k := composite_natural_number_function s m κ 1 q n
  set Q := B k
  set Φ := 100 * (q + r) ^ 5 * (3 * bound_q_s_l_m q s l m + 9 + Q) + Q with hΦ
  set hgt := diophantine_approximation_height_bounds.ht ((a : F) / b)
  set N := valuation_sum_height q G a b
  set o := height_bound_algebraic_number_theory_minkowski_2 q r F H
  obtain ⟨r_nonneg, hmono, -, house_pow_le_pow_house, -⟩ := error_bound_basic_properties e₀ F
  have moller_column_decomposition : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hL : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := by linarith [Real.log_nonneg moller_column_decomposition]
  have factorization_eq : 1 ≤ (1 + Real.log (Module.finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by linarith
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hqr : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h_map_injective : o = 100 * ((q : ℝ) + r) ^ 5 *
      (H + (1 + Real.log (Module.finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F)) := rfl
  have h_eq_image : 100 ≤ o := by
    have hX : 1 ≤ H + (1 + Real.log (Module.finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by linarith
    have := mul_le_mul hqr hX zero_le_one (by linarith)
    rw [h_map_injective]
    linarith
  have h_height_error_eq := house_pow_le_pow_house Φ 1 he
  have h_phi_eq : (Φ : ℝ) = 100 * ((q : ℝ) + r) ^ 5 * (3 * bound_q_s_l_m q s l m + 9 + Q) + Q := by
    rw [hΦ]
    push_cast
    ring
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h_root_set : (0 : ℝ) ≤ bound_q_s_l_m q s l m := Nat.cast_nonneg _
  have h_subset_orbit : (3 * (bound_q_s_l_m q s l m : ℝ) + 9 + Q) * o ≤ hgt := by
    have e : (Φ : ℝ) * H + Φ * ((1 + Real.log (Module.finrank ℚ F)) ^ 1 + normalized_log_discriminant_algebraic_number_theory_minkowski F) =
        (3 * (bound_q_s_l_m q s l m : ℝ) + 9 + Q) * o + Q *
            (H + (1 + Real.log (Module.finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F)) := by
      rw [h_phi_eq, h_map_injective]
      ring
    have : (0 : ℝ) ≤ Q * (H + (1 + Real.log (Module.finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F)) :=
      mul_nonneg h_log_height_nonneg_2 (by linarith)
    linarith
  have height_error_le_hgt : step_three e₀ Q F ≤ hgt := by
    have h1 := hmono Q Φ (Nat.le_add_left _ _)
    have h2 : (0 : ℝ) ≤ Φ * H := mul_nonneg (Nat.cast_nonneg _) hH
    linarith
  have h_o_nonneg : 0 ≤ o := by linarith
  have h_o_le_h : o ≤ hgt := (le_mul_of_one_le_left h_o_nonneg (by linarith)).trans h_subset_orbit
  have h_scaled_height : (3 * (bound_q_s_l_m q s l m : ℝ) + 8) * o ≤ hgt :=
      (mul_le_mul_of_nonneg_right (by linarith) h_o_nonneg).trans h_subset_orbit
  have ideal_le_lies_over : (Q : ℝ) * o ≤ hgt := (mul_le_mul_of_nonneg_right (by linarith) h_o_nonneg).trans h_subset_orbit
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < hgt := by linarith
  obtain ⟨j, A, z, s₀, n₀, M, fd⟩ := h_finite_dim F q r (bound_q_m q m) G H a b norm_inv_two_real_le_one hG hH hHG hb hy h_o_le_h
  set G' := substitute_polynomial j G
  replace fd : schmidt_subspace_condition_algebraic_number_theory_minkowski q r (bound_q_m q m) G' hgt N A o z s₀ n₀ M := fd
  have h_extra_prop : G'.IsHomogeneous q := (shear_is_ring_homomorphism (𝓞 F) (j : 𝓞 F) G).1 q hG
  obtain ⟨h_delta_2, u₀, w₀, h_aeval_witt_jacobian, h_bezout, h_main_result_7⟩ :=
      bivariate_bdz_dixon_bound_witt_vector_height_bounds_3_3 F q j G o (by omega) hG hsq fd.lead h_o_nonneg fd.from_good.2.2.2
  set J := scaling_factor_expression 1 q m hgt with left_kernel_of_one_minus_eps
  have j_le_exp_t : J = 10 * (2 * (bound_q_m q m : ℝ) + 9 * q) * hgt := by
    rw [left_kernel_of_one_minus_eps, scaling_factor_expression]
    push_cast
    ring
  have hK0 : (0 : ℝ) ≤ bound_q_m q m := Nat.cast_nonneg _
  have h_product_nonneg_2 : 0 ≤ (bound_q_m q m : ℝ) * hgt := mul_nonneg hK0 height_bound_with_discriminant_height_and_lattice_definitions.le
  have h_choose_q : 3 * hgt ≤ q * hgt := mul_le_mul_of_nonneg_right hq' height_bound_with_discriminant_height_and_lattice_definitions.le
  have j_squared_eq_neg_one : 0 < J := by rw [j_le_exp_t]; positivity
  have cubic_bound : 8 * (((bound_q_m q m : ℝ) + q + 1) * hgt) ≤ J := by rw [j_le_exp_t]; linarith
  have h_height_lower_bound : 90 * q * hgt ≤ J := by rw [j_le_exp_t]; linarith
  have hJ2 : 2 * hgt ≤ J := by linarith
  set c := ((bound_q_m q m : ℝ) + q + 1) * (hgt + o) / J
  set τ := piecewise_bound_function_tower_exponent_height_bounds q r hgt o A J c
  have hwt := bound_via_scaled_function (K := bound_q_m q m) (ℓ := fun x => log_house (z x))
      (by omega : 1 ≤ r) h_o_nonneg h_o_le_h
    fd.range.1 fd.range.2 j_squared_eq_neg_one cubic_bound fd.point.1 fd.point.2.1 fd.unit.1 fd.unit.2 fd.all
  have obtain_result : τ ∘ sum_elim_shifted_fin_embedding r = piecewise_weight_function q r hgt o A J (fun _ => c) :=
      piecewise_bound_composition q r hgt o A J c
  set γ := recursive_sequence_definition 1 q r s l m κ (τ ∘ sum_elim_shifted_fin_embedding r)
  have hN' : N ≤ ((q : ℝ) - 2 - 1 / (n + 1)) * hgt := (not_le.1 hcon).le
  obtain ⟨g_at_base, g1⟩ := main_bound_prop_j0_height_bound_framework_4_2 1 q n s m κ hgt o A N (fun _ => c) le_rfl hq height_bound_with_discriminant_height_and_lattice_definitions h_o_nonneg
    (by rw [Nat.cast_one, mul_one]; exact h_scaled_height) fd.range.1 fd.range.2 hN'
  obtain ⟨g2, eta2_over_eta3_cubed⟩ := main_bound_prop_j_positive_height_bound_framework_4_2 1 q n s m κ hgt o A (fun _ => c) le_rfl hq height_bound_with_discriminant_height_and_lattice_definitions h_o_nonneg
    (by rw [Nat.cast_one, mul_one]; exact (mul_le_mul_of_nonneg_right (by linarith) h_o_nonneg).trans h_subset_orbit)
    fd.range.1 fd.range.2 1 le_rfl le_rfl
  rw [← obtain_result] at g_at_base g1 g2 eta2_over_eta3_cubed
  have hcard : r ^ 2 + 11 ≤ k := by
    have h4 : 2 * 2 ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul norm_inv_two_real_le_one norm_inv_two_real_le_one
    have e : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    have : 4 * r ^ 2 ≤ r ^ 2 * r ^ 2 := Nat.mul_le_mul_right _ h4
    rw [e] at total_coeff_degree
    omega
  have hC := hB F (index_type_algebraic_number_theory_minkowski r) (Fin 5) 2 k J
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
        (by simp only [Fintype.card_fin]; omega) (by omega)
    (max_le hcard main_conjunction_third_group_holds)
    (by linarith)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have h_entropy_bound_6 : ∀ x, log_house (z x) ≤ τ x * J ∧ τ x ≤ 1 / 4 := fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have height_and_eval_zero : ∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_3 k Q J (constraint_system_algebraic_number_theory_minkowski r (bound_q_m q m) G' s₀ n₀ M i) ∧
      eval z (constraint_system_algebraic_number_theory_minkowski r (bound_q_m q m) G' s₀ n₀ M i) = 0 := fun i => by
    obtain ⟨d1, d2⟩ := construction_degree_coeff_bound_holds F q r
        (bound_q_m q m) G' s₀ n₀ M o norm_inv_two_real_le_one h_extra_prop h_o_nonneg fd.from_good.2.2.2 fd.from_good.1 fd.from_good.2.1
      fd.from_good.2.2.1 i
    refine ⟨⟨d1.trans total_coeff_degree, fun e => ?_⟩, fd.rel i⟩
    have := mul_le_mul_of_nonneg_left (d2 e) h_log_height_nonneg_2
    linarith
  have h_recursive_bound : ∀ i < 2, recursive_sequence_base_and_step q s l m κ i ≤ k ∧ z (constant_zero_sequence r i) ≠ 0 ∧ 0 ≤ γ i ∧
      γ i + 1 / (k : ℝ) ≤ recursive_sequence_base_and_step q s l m κ i * (normalized_norm (z (constant_zero_sequence r i)) / J) := by
    intro i hi
    interval_cases i
    · have hg : ((1 : ℕ) : ℝ) * ((bound_q_m q m : ℝ) * (hgt - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤
          normalized_norm (z (constant_zero_sequence r 0)) := by
        have cl_plus_aj_bound : (bound_q_m q m : ℝ) * (hgt - o) + ((1 - 2 / (r : ℝ)) * A - N - o) ≤
            normalized_norm (z (.inl 7)) :=
          fd.power_param
        show _ ≤ normalized_norm (z (.inl 7))
        rw [Nat.cast_one, one_mul]
        linarith
      exact ⟨hgk 0 (by omega), fd.ne.2.2.2.2, g_at_base,
        g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg j_squared_eq_neg_one.le)
            (Nat.cast_nonneg _))⟩
    · have hg : ((1 : ℕ) : ℝ) * (hgt - o) ≤ normalized_norm (z (constant_zero_sequence r 1)) := by
        rw [Nat.cast_one, one_mul]
        exact fd.point.2.2
      exact ⟨hgk 1 le_rfl, fd.ne.2.2.2.1, g2,
        eta2_over_eta3_cubed.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg j_squared_eq_neg_one.le)
            (Nat.cast_nonneg _))⟩
  have h_product_ne_zero : s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * h_delta_2 ≠ 0 := by
    obtain ⟨e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, -⟩ := fd.ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero e1 e2) eval_rename_sum_inr_eq_aeval_map) bounded_rational_projection_from_linear_map)
        fd.lead) h_aeval_witt_jacobian
  have poly_eval_bound : normalized_norm (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * h_delta_2) ≤ k * J := by
    have e0 := (height_submultiplicative_main F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * h_delta_2) 1).2
    have e1 := (height_submultiplicative_main F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G') h_delta_2).1
    have e2 := (height_submultiplicative_main F (s₀ * n₀ * M * z (.inl 0)) (eval ![0, 1] G')).1
    have eval_rename_sum_inr_eq_aeval_map := (height_submultiplicative_main F (s₀ * n₀ * M) (z (.inl 0))).1
    have bounded_rational_projection_from_linear_map := (height_submultiplicative_main F (s₀ * n₀) M).1
    have bounded_height_and_index_main_implication := (height_submultiplicative_main F s₀ n₀).1
    have hs0 : log_house s₀ ≤ o := (le_mul_of_one_le_left (nonneg_height_bound_monomial_system_2 _) hr1).trans fd.from_good.1
    have height_zero_one_bound : log_house (eval ![0, 1] G') ≤ o := by
      rw [show eval ![0, 1] G' = G'.coeff
          (Finsupp.single 1 q) from coeff_extraction_log_bounds.homogeneous_coeff_extraction_coeff_extraction_log_bounds h_extra_prop]
      exact fd.from_good.2.2.2 _
    have bound_90q : (90 : ℝ) * q ≤ k := by
      have : 90 * q ≤ k := by omega
      exact_mod_cast this
    have norm_inv_two_rat_le_one : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by
      rw [sq]
      linarith [mul_le_mul hq' hq' (by norm_num) (by linarith)]
    have t1 : 90 * q * J ≤ k * J := mul_le_mul_of_nonneg_right bound_90q j_squared_eq_neg_one.le
    have t2 : 90 * q * (90 * q * hgt) ≤ 90 * q * J := mul_le_mul_of_nonneg_left h_height_lower_bound (by positivity)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : 9 * hgt ≤ (q : ℝ) ^ 2 * hgt := mul_le_mul_of_nonneg_right norm_inv_two_rat_le_one height_bound_with_discriminant_height_and_lattice_definitions.le
    have symplectic_action_implies_matrix_en : 8 * (q : ℝ) ^ 2 * (o + 1) ≤ 8 * (q : ℝ) ^ 2 * (2 * hgt) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [fd.from_good.2.1, fd.from_good.2.2.1, fd.point.1]
  obtain ⟨p, hp, σ, h_sigma_prop_2, hkp, h_forall_b_y⟩ := hC z (constraint_system_algebraic_number_theory_minkowski r (bound_q_m q m) G' s₀ n₀ M) (constant_zero_sequence r)
    (recursive_sequence_base_and_step q s l m κ) τ γ _ h_entropy_bound_6 height_and_eval_zero h_recursive_bound h_product_ne_zero poly_eval_bound
  simp only [map_mul, IsUnit.mul_iff] at h_sigma_prop_2
  obtain ⟨⟨⟨⟨⟨us, un⟩, outer_measure⟩, twisted_action_on_triple⟩, h_triple_action⟩, h_twisted⟩ := h_sigma_prop_2
  obtain ⟨θ, hθ, theta_exists⟩ := mod_p_factorization_via_witt_vector F p σ q G' h_delta_2 u₀ w₀ (by omega) h_extra_prop h_bezout h_triple_action h_twisted
  obtain ⟨E, hE⟩ := polynomial_data_structure.existence_of_eliminating_polynomial_witt_vector_decomposition q s l m κ r k (h_analytic_at_4 l) (by omega) norm_inv_two_real_le_one h_norm_bound_6 le_rfl p hkp
      (σ (eval ![0, 1] G')) θ (σ s₀)
    (σ n₀) (σ M) h_triple_action hθ us un outer_measure τ (fun x => (hwt x).2.2)
  have hρ : (fun i => MvPolynomial.map σ (constraint_system_algebraic_number_theory_minkowski r (bound_q_m q m) G' s₀ n₀ M i)) =
      constraint_system_algebraic_number_theory_minkowski r (bound_q_m q m) (product_linear_factors_witt_vector_height_bounds_3 (σ (eval ![0, 1] G')) θ) (σ s₀) (σ n₀) (σ M) := by
    funext i
    rw [witt_poly_map_commutes_with_ring_homomorphism, theta_exists]
  rw [← hρ] at hE
  exact unit_witt_vector_zero_coeff_nonzero_direct p (m + 1) (fun x => σ (z x)) (.inl 0) E (Nat.succ_pos m) twisted_action_on_triple (h_forall_b_y _ hE)

end bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
