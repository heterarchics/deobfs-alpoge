import Proofs.root_height_descent

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial entropy_decomposition_determinant bounded_height_framework.D height_bound_monomial_system

private theorem height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ diophantine_approximation_height_bounds.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem global_bound_from_auxiliary_lemma : derive_global_bound_from_auxiliary := by
  intro B hT hD intro_3 δ K _ _ i G H total_coeff_degree h_pow_bound_8 hH P hP j
  obtain ⟨h0, hmono, independent_on_Z, habs, hmul⟩ := hT K
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = ∑ N ∈ Finset.range (δ + 1), B (28 * δ ^ 9) N := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = (δ + 2) ^ 216 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = (δ + 2) ^ 6 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = q * (S + 1) := ⟨_, rfl⟩
  have h_swap_eq_sum : global_degree_parameter B δ = 4 * C := by
    simp only [global_degree_parameter]
    rw [← hS, ← hq, hC, mul_assoc]
  have hpq : p ≤ q := by rw [hp, hq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have integral_valued_implies_bounded_denominator : 1 ≤ q := by rw [hq]; exact Nat.one_le_pow _ _ (by omega)
  have spectrum_map_comp : 1 ≤ C := by rw [hC]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hpS : p * S ≤ C := by rw [hC]; exact Nat.mul_le_mul hpq (Nat.le_succ S)
  have hx : (1 : ℝ) ≤ (δ : ℝ) + 2 := by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]
  have ceiling_quotient_formula : ((δ : ℝ) + 2) ^ 6 ≤ ((δ : ℝ) + 2) ^ 216 := pow_le_pow_right₀ hx (by norm_num)
  have degree_formula_local_embedding_approximation : ((δ : ℝ) + 2) ^ 210 ≤ ((δ : ℝ) + 2) ^ 216 := pow_le_pow_right₀ hx (by norm_num)
  have unit_shift_lemma : (1 : ℝ) ≤ ((δ : ℝ) + 2) ^ 6 := one_le_pow₀ hx
  have pair_four_eq_neg_2 : ((δ : ℝ) + 2) ^ 6 * ((δ : ℝ) + 2) ^ 210 = ((δ : ℝ) + 2) ^ 216 := by rw [← pow_add]
  have pair_five_eq_inv : (q : ℝ) = ((δ : ℝ) + 2) ^ 216 := by rw [hq, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  have bounded_isotropic_set_cardinality : (p : ℝ) = ((δ : ℝ) + 2) ^ 6 := by rw [hp, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  obtain ⟨N, hN, G', α, β, lam, h_condition_3, h_is_unit_diff, h_cone_admissibility⟩ := hD δ K i G H total_coeff_degree h_pow_bound_8 hH
  have existence_special_eigenvector := h_cone_admissibility P hP j
  rw [h_swap_eq_sum]
  generalize ((δ : ℝ) + 2) ^ 6 = a at *
  generalize ((δ : ℝ) + 2) ^ 210 = c at *
  generalize ((δ : ℝ) + 2) ^ 216 = e at *
  clear hp hq
  have h_alg_indep_apply : 0 ≤ H := (height_nonneg_height_reduction_main_theorem _).trans (hH 0)
  have hL : 0 ≤ Real.log (Module.finrank ℚ K) := Real.log_natCast_nonneg _
  have hE : 0 ≤ height_bound_constant_def K := add_nonneg (by linarith) (by linarith)
  have hCE : (C : ℝ) * height_bound_constant_def K ≤ height_error_bound C K := by simpa [height_bound_constant_def] using habs C 1 spectrum_map_comp
  have h_c_le_t : (C : ℝ) ≤ height_error_bound C K := independent_on_Z C
  have h4 : (4 : ℝ) * height_error_bound C K ≤ height_error_bound (4 * C) K := by exact_mod_cast hmul C 4
  have h_iterate_bound_16 : ((4 * C : ℕ) : ℝ) = 4 * (C : ℝ) := by push_cast; ring
  rw [h_iterate_bound_16]
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have cone_element_from_finset : (C : ℝ) = e * (S + 1) := by rw [hC, ← pair_five_eq_inv]; push_cast; ring
  have he1 : (1 : ℝ) ≤ e := by rw [← pair_five_eq_inv]; exact_mod_cast integral_valued_implies_bounded_denominator
  have heC : e ≤ C := by rw [cone_element_from_finset]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have h_charpoly_eval : (C : ℝ) * H ≤ 4 * C * H := by
    have : 0 ≤ (C : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) h_alg_indep_apply
    linarith
  rcases existence_special_eigenvector with h_j_bound_2 | ⟨s, t, hst, h_bound_34⟩
  · have a1 : c * H ≤ C * H := mul_le_mul_of_nonneg_right (degree_formula_local_embedding_approximation.trans heC) h_alg_indep_apply
    have a2 : c * height_bound_constant_def K ≤ C * height_bound_constant_def K := mul_le_mul_of_nonneg_right (degree_formula_local_embedding_approximation.trans heC) hE
    have a3 : c * (H + height_bound_constant_def K) = c * H + c * height_bound_constant_def K := by ring
    linarith
  have h_norm_sq_nonneg := intro_3 (28 * δ ^ 9) N K G' α β lam h_condition_3 s t hst
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = B (28 * δ ^ 9) N := ⟨_, rfl⟩
  rw [← hb] at h_norm_sq_nonneg
  have h_lin_indep_4 : b ≤ S := by
    rw [hb, hS]
    exact Finset.single_le_sum (f := fun N => B (28 * δ ^ 9) N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have h_b_le_s : (b : ℝ) ≤ S := by exact_mod_cast h_lin_indep_4
  have corollary_Q : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have he0 : (0 : ℝ) ≤ e := by linarith
  have d_le_h : (b : ℝ) * problem_complexity_measure G' α β lam ≤ b * (c * (H + height_bound_constant_def K)) := mul_le_mul_of_nonneg_left h_is_unit_diff corollary_Q
  have hP1 : a * (H + 1 + diophantine_approximation_height_bounds.ht t) ≤ a * (H + 1 + (b * (c * (H + height_bound_constant_def K)) + height_error_bound b K)) :=
    mul_le_mul_of_nonneg_left (by linarith) ha0
  have exp_nilpotent_intertiner : a * (H + 1 + (b * (c * (H + height_bound_constant_def K)) + height_error_bound b K)) =
      (a + e * b) * H + a + e * b * height_bound_constant_def K + a * height_error_bound b K := by rw [← pair_four_eq_neg_2]; ring
  have h_remainder_9 : e * b ≤ e * S := mul_le_mul_of_nonneg_left h_b_le_s he0
  have bilinear_form_action_on_e_j : e * S + e ≤ C := by rw [cone_element_from_finset]; linarith
  have quadruple_a_plus_eight_b_plus_five : (a + e * b) * H ≤ C * H := mul_le_mul_of_nonneg_right (by linarith) h_alg_indep_apply
  have t1 : a ≤ height_error_bound C K := by linarith
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : e * b * height_bound_constant_def K ≤ height_error_bound C K :=
    (mul_le_mul_of_nonneg_right (by linarith : e * b ≤ C) hE).trans hCE
  have t2 : a * height_error_bound b K ≤ height_error_bound C K := by
    have e1 : a * height_error_bound b K ≤ a * height_error_bound S K := mul_le_mul_of_nonneg_left (hmono b S h_lin_indep_4) ha0
    have e2 : (p : ℝ) * height_error_bound S K ≤ height_error_bound (p * S) K := hmul S p
    have eval_rename_sum_inr_eq_aeval_map := hmono _ _ hpS
    rw [bounded_isotropic_set_cardinality] at e2
    linarith
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski
