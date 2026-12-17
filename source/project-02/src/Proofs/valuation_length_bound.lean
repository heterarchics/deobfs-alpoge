import Proofs.sieve_bilinear_axioms
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function transcendence_basis_structure)
open bounded_height_framework.G (partition_block is_norm_on_R2)

section
variable {A : masking_structure} {n : ℕ} {K : valuation_system_axioms A n}

private theorem length_valuation_bound (h : K.arithmetic_intersection_structure) {ℓ N X₀ w_param_4 : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (ell_le_l : ℓ ≤ K.L) (h_x_nonneg : 0 ≤ X₀) (h_16 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (h_nonneg_15 : 0 ≤ w_param_4) (error_upper_bound : w_param_4 ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.scaled_lambda 50 * X₀ + K.scaled_lambda 60 * (w_param_4 + 2 * (N * K.scaled_lambda 50)) + 1) ≤
      N * ((K.scaled_lambda 9 - 2 * K.scaled_lambda 10) * K.lam * K.J) := by
  have left_kernel_of_one_minus_eps := h.j_positive
  have is_homogeneous_2 := h.lam_pos_parameter_bounds_inequalities
  have hQ := h.q_positive
  have hL := h.L_pos
  have valuation_bound_submodule_2 : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg valuation_bound_submodule_2 (mul_nonneg is_homogeneous_2.le left_kernel_of_one_minus_eps.le)
  have power_shift_identity_2 : (K.Q : ℝ) ^ 8 * K.scaled_lambda 50 = K.scaled_lambda 42 :=
    h.w_power_shift (a := 8) (i := 42) (j := 50) (by norm_num)
  have h_power_shift_2 : (K.Q : ℝ) ^ 31 * K.scaled_lambda 73 = K.scaled_lambda 42 :=
    h.w_power_shift (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.scaled_lambda 60 = K.scaled_lambda 73 * K.J := valuation_system_axioms.arithmetic_intersection_structure.L_w_shift_by_13 60
  have b₁ : ℓ * (N * K.scaled_lambda 50 * X₀) ≤ K.scaled_lambda 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right ell_le_l h_x_nonneg).trans h_16
    calc ℓ * (N * K.scaled_lambda 50 * X₀) = (N * K.scaled_lambda 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.scaled_lambda 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg valuation_bound_submodule_2 (h.w_pos 50).le)
      _ = K.scaled_lambda 42 * (N * (K.lam * K.J)) / 2 := by rw [← power_shift_identity_2]; ring
  have b₂ : ℓ * (K.scaled_lambda 60 * (w_param_4 + 2 * (N * K.scaled_lambda 50))) ≤ K.scaled_lambda 42 * (N * (K.lam * K.J)) := by
    have scaled_lambda_le_2 : K.scaled_lambda 50 ≤ K.lam := (h.w_antitone (Nat.zero_le 50)).trans_eq valuation_system_axioms.arithmetic_intersection_structure.zero_index_equals_lambda
    have opaque_X_property_from_group_data : w_param_4 + 2 * (N * K.scaled_lambda 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left scaled_lambda_le_2 valuation_bound_submodule_2
      linarith
    have card_lower_bound_3 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.hundred_q_pow_i_le_q_pow_j (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.q_at_least_one]
    have h_div_le_self := (h.w_pos 60).le
    have h_pos_le := (h.w_pos 73).le
    calc ℓ * (K.scaled_lambda 60 * (w_param_4 + 2 * (N * K.scaled_lambda 50)))
        ≤ K.L * (K.scaled_lambda 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul ell_le_l (mul_le_mul_of_nonneg_left opaque_X_property_from_group_data h_div_le_self)
            (mul_nonneg h_div_le_self (add_nonneg h_nonneg_15
              (mul_nonneg zero_le_two (mul_nonneg valuation_bound_submodule_2 (h.w_pos 50).le)))) hL.le
      _ = (K.scaled_lambda 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.scaled_lambda 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.scaled_lambda 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.scaled_lambda 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left card_lower_bound_3 h_pos_le) hP
      _ = K.scaled_lambda 42 * (N * (K.lam * K.J)) := by rw [← h_power_shift_2]; ring
  have b₃ : ℓ ≤ K.scaled_lambda 42 * (N * (K.lam * K.J)) := by
    have length_le_diam : K.L ≤ K.J := div_le_self left_kernel_of_one_minus_eps.le (h.q_pow_ge_one 13)
    have h1 : 1 ≤ K.scaled_lambda 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.w_ge_one_bounded (by norm_num)) hN) h.lam_ge_one_parameter_bounds_inequalities
    calc ℓ ≤ K.J := ell_le_l.trans length_le_diam
      _ ≤ (K.scaled_lambda 42 * N * K.lam) * K.J := le_mul_of_one_le_left left_kernel_of_one_minus_eps.le h1
      _ = K.scaled_lambda 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.scaled_lambda 10 + 3 * K.scaled_lambda 42 ≤ K.scaled_lambda 9 := by
    have c₁ := h.w_strict_shrink (i := 9) (j := 10) (by norm_num)
    have c₂ := h.w_strict_shrink (i := 41) (j := 42) (by norm_num)
    have c₃ := h.w_antitone (i := 9) (j := 41) (by norm_num)
    linarith [h.w_pos 9, h.w_pos 10, h.w_pos 42]
  have mul_le_mul_right_6 := mul_le_mul_of_nonneg_right hm hP
  have scaled_lambda_nonneg_2 : 0 ≤ K.scaled_lambda 42 * (N * (K.lam * K.J)) := mul_nonneg (h.w_pos 42).le hP
  have hsplit : ℓ * (N * K.scaled_lambda 50 * X₀ + K.scaled_lambda 60 * (w_param_4 + 2 * (N * K.scaled_lambda 50)) + 1) =
      ℓ * (N * K.scaled_lambda 50 * X₀) + ℓ * (K.scaled_lambda 60 * (w_param_4 + 2 * (N * K.scaled_lambda 50))) + ℓ := by ring
  have hgoal : N * ((K.scaled_lambda 9 - 2 * K.scaled_lambda 10) * K.lam * K.J) =
      K.scaled_lambda 9 * (N * (K.lam * K.J)) - 2 * (K.scaled_lambda 10 * (N * (K.lam * K.J))) := by ring
  have scaled_lambda_bound : 2 * (K.scaled_lambda 10 * (N * (K.lam * K.J))) + 3 * (K.scaled_lambda 42 * (N * (K.lam * K.J))) ≤
      K.scaled_lambda 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.scaled_lambda 10 + 3 * K.scaled_lambda 42) * (N * (K.lam * K.J)) =
        2 * (K.scaled_lambda 10 * (N * (K.lam * K.J))) + 3 * (K.scaled_lambda 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

theorem main_result_261 : implication_l_sieve_bilinear_intersection_axioms := by
  intro filtration_from_base weight_bound_from_filtration existence_from_bounds prop_f_sieve_bilinear h_sieve_axioms prop_i_approx_dist A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have scaled_reduction := filtration_from_base K dep τ h hs
  have product_at_index_definition := weight_bound_from_filtration K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have nonvanishing_log_representation : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have nonneg_l : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) nonvanishing_log_representation
  have ell_le_l : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.root_in_subfield.1])
  obtain ⟨a, a_exists_2, witness_component_2, h_obtained, h_last_component_40⟩ :=
    existence_from_bounds K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have lie_algebra_data_2 : K.circuit_decomposition_def R.Z (K.row_at_label (extended_index_type_sieve_bilinear_intersection_axioms K dep)) a y (N * K.scaled_lambda 50) 10 (K.Q ^ 10) :=
    prop_f_sieve_bilinear K h (lift_to_extended_index K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.indexed_family_indep.1 scaled_reduction.fin3_embedding_injective scaled_reduction.kind.2
      a_exists_2 witness_component_2 hy
  have flat_case_split : K.S.good_tuple_structure_truncated_gauge_approximation R.Z ((10 : ℕ) * K.π) :=
    ((h_sieve_axioms K h).2 R.Z (weight_function_sieve_bilinear_intersection_axioms K dep τ) R.indexed_family_indep scaled_reduction.card.1).1 (fun α => (scaled_reduction.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.hundred_q_pow_i_le_q_pow_j_nat (i := 10) (j := 59) (by norm_num)
    have h2 := h.q_pow_ge_one_nat 10
    omega
  have dst := (prop_i_approx_dist K h R.Z (K.row_at_label (extended_index_type_sieve_bilinear_intersection_axioms K dep)) a (coefficient_zero_on_inr K dep τ) y R.y₀ (N * K.scaled_lambda 50) (K.scaled_lambda 60)
    10 100 (K.Q ^ 10) 1 flat_case_split lie_algebra_data_2 R.lie_algebra_data_3 le_rfl (by norm_num) hc).2.1
  have eval_right_branch := ((A.prime_subgroup q).parallelogram_and_inner_product_inequality y ((m : ℝ≥0) • R.y₀)).1
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.bregman_smul_right, NNReal.coe_natCast] at eval_right_branch
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * inner_product_form y.shift_by_neg_mean R.y₀.shift_by_neg_mean) ≤
      Real.log ((q : ℕ) : ℝ) * (A.prime_subgroup q).b y (R.scaled_y0 q m) :=
    mul_le_mul_of_nonneg_left eval_right_branch nonvanishing_log_representation
  have h_x_nonneg : 0 ≤ kernel_induced_distance K.S (coefficient_zero_on_inr K dep τ) 0 := by unfold kernel_induced_distance; exact Real.sqrt_nonneg _
  have h_nonneg_15 : 0 ≤ kernel_induced_distance K.S a 0 := by unfold kernel_induced_distance; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (atom_collection K.S (fun x => (a x : ℝ))
      (fun x => (coefficient_zero_on_inr K dep τ x : ℝ)) - (N * K.scaled_lambda 50 * kernel_induced_distance K.S (coefficient_zero_on_inr K dep τ) 0 +
        K.scaled_lambda 60 * (kernel_induced_distance K.S a 0 + 2 * (N * K.scaled_lambda 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * inner_product_form y.shift_by_neg_mean R.y₀.shift_by_neg_mean :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) nonneg_l
  have h_sum_bound_4 := length_valuation_bound h (N := N) (Nat.one_le_cast.2 hN) nonneg_l ell_le_l h_x_nonneg product_at_index_definition.all h_nonneg_15 h_obtained
  linarith [h_last_component_40, hI, hb, h_sum_bound_4]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
