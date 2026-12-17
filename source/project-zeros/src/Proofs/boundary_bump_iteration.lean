module
public import Proofs.inductive_sieve_growth
public import Proofs.gap_condition_decomposition
public import Proofs.admissible_function_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.subexponential_matrix
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

variable {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ}
  {θ : ℝ≥0} {Hn J h_lo_eq_a h_embedding_eq_2 lo U h_decomp_data_3 decomp_proximity h_weight_bound_13 h_decomp_proximity bool_prod_fin_succ2 bounded_kernel_set modular_forms_units_bounds h_decomp_weight h_b_bound h_delta_eq_2 h_decomp_data h_decomp_data_2 h_weight_bound_10 h_weight_bound_11 h_decomp_5 term_smetkq h_extra_7 h_weight_bound_9 : ℝ}

namespace perm_agreeing_below

def iterate_boundary_bump (e : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => e
  | k + 1 => shift_exponents_at_s (iterate_boundary_bump e k) k

theorem iterate_boundary_bump_succ (e : ℕ → ℕ) (k : ℕ) : iterate_boundary_bump e (k + 1) = shift_exponents_at_s (iterate_boundary_bump e k) k := rfl

theorem boundary_bump_explicit_form (e : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    iterate_boundary_bump e k j = if j = 0 then e 0 - 1 else if j = k then e k + 1 else e j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | transition_matrix_existence
    · rw [iterate_boundary_bump_succ]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [iterate_boundary_bump, shift_exponents_at_s]
      · rcases eq_or_ne j 1 with rfl | hj1
        · simp [iterate_boundary_bump, shift_exponents_at_s]
        · simp [iterate_boundary_bump, shift_exponents_at_s, Function.update_apply, hj0, hj1]
    · have h_zero_ne_k : k ≠ 0 := transition_matrix_existence.ne'
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [iterate_boundary_bump_succ, shift_exponents_at_s, Function.update_apply, ih transition_matrix_existence, h_zero_ne_k, h_zero_ne_k.symm]
      · rcases eq_or_ne j k with rfl | hjk
        · simp [iterate_boundary_bump_succ, shift_exponents_at_s, Function.update_apply, ih transition_matrix_existence, hj0, h_zero_ne_k]
        · rcases eq_or_ne j (k + 1) with rfl | h_ne
          · simp [iterate_boundary_bump_succ, shift_exponents_at_s, Function.update_apply, ih transition_matrix_existence, h_zero_ne_k]
          · simp [iterate_boundary_bump_succ, shift_exponents_at_s, Function.update_apply, ih transition_matrix_existence, hj0, hjk, h_ne]

theorem monotone_boundary_bump_iteration (hη : 0 ≤ η) {a b : ℕ} (hab : a ≤ b) : weighted_entropy_sum_gap_condition_sieve_construction η m f a ≤ weighted_entropy_sum_gap_condition_sieve_construction η m f b := by
  unfold weighted_entropy_sum_gap_condition_sieve_construction grid_function_type.wt
  refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))
  simp only [grid_function_type.exists_J_prime_halved]
  split_ifs <;> simp <;> omega

theorem nonneg_boundary_bump_iteration (hη : 0 ≤ η) (s : ℕ) : 0 ≤ weighted_entropy_sum_gap_condition_sieve_construction η m f s := by
  unfold weighted_entropy_sum_gap_condition_sieve_construction grid_function_type.wt
  refine Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  exact mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))

theorem beta_T_bounds {e : ℕ → ℕ} (he0 : 1 ≤ e 0) (sieve_card_bound : ∀ α ≤ m, h_lo_eq_a + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ h_embedding_eq_2) (k : ℕ) :
    ∀ α ≤ m, h_lo_eq_a ≤ iterate_boundary_bump e k α ∧ (iterate_boundary_bump e k α : ℝ) + 1 ≤ h_embedding_eq_2 := by
  intro α hα
  obtain ⟨h1, h2⟩ := sieve_card_bound α hα
  rcases Nat.eq_zero_or_pos k with rfl | transition_matrix_existence
  · exact ⟨by simp only [iterate_boundary_bump]; linarith, by simp only [iterate_boundary_bump]; linarith⟩
  · rw [boundary_bump_explicit_form e transition_matrix_existence α]
    split_ifs with ha0 hak
    · subst ha0
      rw [Nat.cast_sub he0]; push_cast
      exact ⟨by linarith, by linarith⟩
    · subst hak; push_cast
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩

theorem power_inequality_boundary_bump {e : ℕ → ℕ} {S k : ℕ} (sieve_nonzero_cond : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (h_local_property : k < S) : Hn * J * 2 ^ iterate_boundary_bump e k k ≤ (2 : ℝ) ^ iterate_boundary_bump e k (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | transition_matrix_existence
  · have hg := sieve_nonzero_cond 0 h_local_property
    show Hn * J * 2 ^ e 0 ≤ (2 : ℝ) ^ e (0 + 1)
    have hp : (0 : ℝ) < 2 ^ e 0 := by positivity
    have hq : (0 : ℝ) < 2 ^ e (0 + 1) := by positivity
    rw [pow_succ] at hg
    by_cases h_height_nonneg_4 : 0 ≤ Hn * J
    · linarith [mul_nonneg h_height_nonneg_4 hp.le]
    · linarith [mul_neg_of_neg_of_pos (not_le.mp h_height_nonneg_4) hp]
  · rw [boundary_bump_explicit_form e transition_matrix_existence k, boundary_bump_explicit_form e transition_matrix_existence (k + 1)]
    simpa [transition_matrix_existence.ne'] using sieve_nonzero_cond k h_local_property

theorem prime_scaled_bound {A : ℝ≥0} {S k : ℕ} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A) (hk : k ≤ S) :
    ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) = A - 2 * k * θ := by
  have h_ker_finrank_eq : (k : ℝ) ≤ S := by exact_mod_cast hk
  have hle : 2 * (k : ℝ≥0) * θ ≤ A := by
    rw [← NNReal.coe_le_coe]; push_cast
    have := mul_le_mul_of_nonneg_right h_ker_finrank_eq θ.coe_nonneg
    linarith
  rw [NNReal.coe_sub hle]; push_cast; ring

theorem action_2 (hh : 0 ≤ h) (hη : 0 ≤ η) {A : ℝ≥0} (hA1 : A ≤ 1) {S k : ℕ} (hk : k ≤ S) :
    (A : ℝ) * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f k - weighted_entropy_sum_gap_condition_sieve_construction η m f 0) * Real.log 2 ≤ h * weighted_entropy_sum_gap_condition_sieve_construction η m f S * Real.log 2 := by
  have nonvanishing_log_representation : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_a_ge_one : (A : ℝ) ≤ 1 := by exact_mod_cast hA1
  have hx : 0 ≤ weighted_entropy_sum_gap_condition_sieve_construction η m f k - weighted_entropy_sum_gap_condition_sieve_construction η m f 0 := sub_nonneg.2 (monotone_boundary_bump_iteration hη (Nat.zero_le k))
  have h_local_property := monotone_boundary_bump_iteration (m := m) (f := f) hη hk
  have h_last_bound_3 := nonneg_boundary_bump_iteration (m := m) (f := f) hη 0
  calc (A : ℝ) * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f k - weighted_entropy_sum_gap_condition_sieve_construction η m f 0) * Real.log 2
      = A * (h * (weighted_entropy_sum_gap_condition_sieve_construction η m f k - weighted_entropy_sum_gap_condition_sieve_construction η m f 0) * Real.log 2) := by ring
    _ ≤ 1 * (h * (weighted_entropy_sum_gap_condition_sieve_construction η m f k - weighted_entropy_sum_gap_condition_sieve_construction η m f 0) * Real.log 2) :=
        mul_le_mul_of_nonneg_right h_a_ge_one (mul_nonneg (mul_nonneg hh hx) nonvanishing_log_representation.le)
    _ ≤ h * weighted_entropy_sum_gap_condition_sieve_construction η m f S * Real.log 2 := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hh) nonvanishing_log_representation.le

theorem stepwise_state_construction (h_special_eigenvector_2 : inductive_step_with_growth w sc h η m f θ Hn J h_lo_eq_a h_embedding_eq_2 lo U h_decomp_data_3 decomp_proximity h_weight_bound_13 h_decomp_proximity bool_prod_fin_succ2 bounded_kernel_set modular_forms_units_bounds h_decomp_weight h_b_bound h_delta_eq_2 h_extra_7)
    (hh : 0 ≤ h) (hη : 0 ≤ η) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {S : ℕ} (local_smoothness : S ≤ m)
    (sieve_nonzero_cond : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (sieve_card_bound : ∀ α ≤ m, h_lo_eq_a + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ h_embedding_eq_2) {A : ℝ≥0} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A)
    (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + 2 * h * weighted_entropy_sum_gap_condition_sieve_construction η m f S * Real.log 2 + S * bool_prod_fin_succ2 + h_decomp_data ≤ h_decomp_data_3) (hR : R + S * bounded_kernel_set + h_decomp_data_2 ≤ decomp_proximity)
    (h_o_nonneg : 0 ≤ o) (ho : o + S * modular_forms_units_bounds + h_weight_bound_10 ≤ h_weight_bound_13) (hε0 : 0 ≤ ε) (hε : ε + S * h_decomp_weight ≤ h_decomp_proximity)
    (remainder_containment : 0 ≤ modular_forms_units_bounds) (h_algebra_map : 0 ≤ h_decomp_weight) (h_compact_covering : 0 ≤ bool_prod_fin_succ2) (nonneg_6 : 0 ≤ h_decomp_data) (hKr : 0 ≤ bounded_kernel_set) (nonneg_bound : 0 ≤ h_decomp_data_2)
    (inverse_power_result : 0 ≤ h_weight_bound_10) (hUc : Uc ≤ U) (hU : h_embedding_eq_2 * Real.log 2 + h_extra_7 + h_weight_bound_9 + S * h_b_bound + h_decomp_5 ≤ Uc)
    (hKu : 0 ≤ h_b_bound) (h_nonneg_25 : 0 ≤ h_decomp_5) (nonneg_3 : 0 ≤ h_weight_bound_9) (st : combined_hypothesis_type_with_grid w sc h η m f e A D R o ε) (k : ℕ)
    (hk : k ≤ S) :
    ∃ st' : combined_hypothesis_type_with_grid w sc h η m f (iterate_boundary_bump e k) (A - 2 * (k : ℝ≥0) * θ)
      (D + A * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f k - weighted_entropy_sum_gap_condition_sieve_construction η m f 0) * Real.log 2 + k * bool_prod_fin_succ2) (R + k * bounded_kernel_set) (o + k * modular_forms_units_bounds)
      (ε + k * h_decomp_weight),
      ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate A (wrapped_shifted_frequency_grid m f))) st.y lo Uc δ →
        zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate (A - 2 * (k : ℝ≥0) * θ) (wrapped_shifted_frequency_grid m f))) st'.y lo (Uc - k * h_b_bound)
          (δ + k * h_delta_eq_2) := by
  have nonvanishing_log_representation : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_siegel_exists : (0 : ℝ) ≤ θ := θ.coe_nonneg
  induction k with
  | zero =>
    have h0 : A - 2 * ((0 : ℕ) : ℝ≥0) * θ = A := by simp
    rw [h0]
    obtain ⟨s', hs'⟩ := approximation_data_admissible_function_sieve.mono
      (D' := D + A * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f 0 - weighted_entropy_sum_gap_condition_sieve_construction η m f 0) * Real.log 2 + ((0 : ℕ) : ℝ) * bool_prod_fin_succ2)
      (R' := R + ((0 : ℕ) : ℝ) * bounded_kernel_set) (o' := o + ((0 : ℕ) : ℝ) * modular_forms_units_bounds) (ε' := ε + ((0 : ℕ) : ℝ) * h_decomp_weight)
      (by simp) (by simp) (by simp) (by simp) st
    refine ⟨s', fun δ hδ => ?_⟩
    rw [hs']
    exact mono_in_U_delta (by simp) (by simp) hδ
  | succ k ih =>
    have h_local_property : k < S := hk
    obtain ⟨sk, hsk⟩ := ih h_local_property.le
    have h_scaled_variance := prime_scaled_bound (θ := θ) hA h_local_property.le
    have h_ker_finrank_eq : (k : ℝ) + 1 ≤ S := by exact_mod_cast hk
    have final_assembly_result : k < m := lt_of_lt_of_le h_local_property local_smoothness
    have h1 : 1 ≤ iterate_boundary_bump e k k := by
      rcases Nat.eq_zero_or_pos k with rfl | transition_matrix_existence
      · exact he0
      · rw [boundary_bump_explicit_form e transition_matrix_existence]; split_ifs <;> omega
    have imaginary_part_inequality : 1 / 2 + 2 * (θ : ℝ) ≤ ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) := by
      rw [h_scaled_variance]
      have := mul_le_mul_of_nonneg_right h_ker_finrank_eq h_siegel_exists
      linarith
    have main_implication_one_holds_number_theoretic_transfer : A - 2 * (k : ℝ≥0) * θ ≤ 1 := tsub_le_self.trans hA1
    have hx : 0 ≤ weighted_entropy_sum_gap_condition_sieve_construction η m f k - weighted_entropy_sum_gap_condition_sieve_construction η m f 0 := sub_nonneg.2 (monotone_boundary_bump_iteration hη (Nat.zero_le k))
    have disc_nonneg : 0 ≤ D + A * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f k - weighted_entropy_sum_gap_condition_sieve_construction η m f 0) * Real.log 2 + k * bool_prod_fin_succ2 := by
      have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) hx) nonvanishing_log_representation.le
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_compact_covering
      linarith
    have weight_proximity_bound : D + A * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f k - weighted_entropy_sum_gap_condition_sieve_construction η m f 0) * Real.log 2 + k * bool_prod_fin_succ2
        + h * weighted_entropy_sum_gap_condition_sieve_construction η m f (k + 1) * Real.log 2 + bool_prod_fin_succ2 ≤ h_decomp_data_3 := by
      have e1 := action_2 (m := m) (f := f) hh hη hA1 h_local_property.le
      have e2 : h * weighted_entropy_sum_gap_condition_sieve_construction η m f (k + 1) * Real.log 2 ≤ h * weighted_entropy_sum_gap_condition_sieve_construction η m f S * Real.log 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (monotone_boundary_bump_iteration hη hk) hh) nonvanishing_log_representation.le
      have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_right h_ker_finrank_eq h_compact_covering
      linarith
    have h_intro_var_30 : R + k * bounded_kernel_set + bounded_kernel_set ≤ decomp_proximity := by
      have := mul_le_mul_of_nonneg_right h_ker_finrank_eq hKr; linarith
    have h_nonneg_expr_3 : 0 ≤ o + k * modular_forms_units_bounds := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) remainder_containment; linarith
    have o_k_le_sum : o + k * modular_forms_units_bounds + modular_forms_units_bounds ≤ h_weight_bound_13 := by
      have := mul_le_mul_of_nonneg_right h_ker_finrank_eq remainder_containment; linarith
    have h_nonneg_expression_2 : 0 ≤ ε + k * h_decomp_weight := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_algebra_map; linarith
    have h_bound_109 : ε + k * h_decomp_weight ≤ h_decomp_proximity := by
      have := mul_le_mul_of_nonneg_right h_ker_finrank_eq h_algebra_map; linarith
    have h_uc_le_u : Uc - k * h_b_bound ≤ U := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hKu; linarith
    have h_upper_bound_7 : h_embedding_eq_2 * Real.log 2 + h_extra_7 ≤ Uc - k * h_b_bound := by
      have := mul_le_mul_of_nonneg_right h_ker_finrank_eq hKu; linarith
    obtain ⟨s1, hs1⟩ := h_special_eigenvector_2 k (iterate_boundary_bump e k) (A - 2 * (k : ℝ≥0) * θ)
      (D + A * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f k - weighted_entropy_sum_gap_condition_sieve_construction η m f 0) * Real.log 2 + k * bool_prod_fin_succ2) (R + k * bounded_kernel_set) (o + k * modular_forms_units_bounds)
      (ε + k * h_decomp_weight) (Uc - k * h_b_bound) final_assembly_result h1 (power_inequality_boundary_bump sieve_nonzero_cond h_local_property) (beta_T_bounds he0 sieve_card_bound k) imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer disc_nonneg weight_proximity_bound h_intro_var_30 h_nonneg_expr_3 o_k_le_sum h_nonneg_expression_2 h_bound_109
      h_uc_le_u h_upper_bound_7 sk
    have submatrix_from_rows : A - 2 * (k : ℝ≥0) * θ - 2 * θ = A - 2 * ((k + 1 : ℕ) : ℝ≥0) * θ := by
      rw [tsub_tsub]; congr 1; push_cast; ring
    rw [← submatrix_from_rows, iterate_boundary_bump_succ]
    have hD' : D + A * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f k - weighted_entropy_sum_gap_condition_sieve_construction η m f 0) * Real.log 2 + k * bool_prod_fin_succ2 +
        ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f (k + 1) - weighted_entropy_sum_gap_condition_sieve_construction η m f k) * Real.log 2 + bool_prod_fin_succ2 ≤
        D + A * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f (k + 1) - weighted_entropy_sum_gap_condition_sieve_construction η m f 0) * Real.log 2 + ((k + 1 : ℕ) : ℝ) * bool_prod_fin_succ2 := by
      rw [h_scaled_variance]
      have hΔ : 0 ≤ h * (weighted_entropy_sum_gap_condition_sieve_construction η m f (k + 1) - weighted_entropy_sum_gap_condition_sieve_construction η m f k) * Real.log 2 :=
        mul_nonneg (mul_nonneg hh (sub_nonneg.2 (monotone_boundary_bump_iteration hη (Nat.le_succ k)))) nonvanishing_log_representation.le
      have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_siegel_exists) hΔ
      push_cast
      linarith
    obtain ⟨s2, pfaffian_as_determinant_of_submatrix⟩ := approximation_data_admissible_function_sieve.mono
      (D' := D + A * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f (k + 1) - weighted_entropy_sum_gap_condition_sieve_construction η m f 0) * Real.log 2 + ((k + 1 : ℕ) : ℝ) * bool_prod_fin_succ2)
      (R' := R + ((k + 1 : ℕ) : ℝ) * bounded_kernel_set) (o' := o + ((k + 1 : ℕ) : ℝ) * modular_forms_units_bounds)
      (ε' := ε + ((k + 1 : ℕ) : ℝ) * h_decomp_weight) hD' (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) s1
    refine ⟨s2, fun δ hδ => ?_⟩
    rw [pfaffian_as_determinant_of_submatrix]
    exact mono_in_U_delta (by push_cast; linarith) (by push_cast; linarith) (hs1 (δ + k * h_delta_eq_2) (hsk δ hδ))

end perm_agreeing_below

open perm_agreeing_below in
theorem full_state_construction (h_special_eigenvector_2 : inductive_step_with_growth w sc h η m f θ Hn J h_lo_eq_a h_embedding_eq_2 lo U h_decomp_data_3 decomp_proximity h_weight_bound_13 h_decomp_proximity bool_prod_fin_succ2 bounded_kernel_set modular_forms_units_bounds h_decomp_weight h_b_bound h_delta_eq_2 h_extra_7)
    (h_inductive_step : inductive_step_initial_update w sc h η m f h_lo_eq_a h_embedding_eq_2 lo U h_decomp_data_3 decomp_proximity h_weight_bound_13 h_decomp_data h_decomp_data_2 h_weight_bound_10 h_weight_bound_11 h_decomp_5 term_smetkq h_weight_bound_9)
    (hh : 0 ≤ h) (hη : 0 ≤ η) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {S : ℕ} (hS1 : 1 ≤ S) (local_smoothness : S ≤ m)
    (sieve_nonzero_cond : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (sieve_card_bound : ∀ α ≤ m, h_lo_eq_a + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ h_embedding_eq_2) {A : ℝ≥0} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A)
    (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + 2 * h * weighted_entropy_sum_gap_condition_sieve_construction η m f S * Real.log 2 + S * bool_prod_fin_succ2 + h_decomp_data ≤ h_decomp_data_3) (hR : R + S * bounded_kernel_set + h_decomp_data_2 ≤ decomp_proximity)
    (h_o_nonneg : 0 ≤ o) (ho : o + S * modular_forms_units_bounds + h_weight_bound_10 ≤ h_weight_bound_13) (hε0 : 0 ≤ ε) (hε : ε + S * h_decomp_weight ≤ h_decomp_proximity)
    (remainder_containment : 0 ≤ modular_forms_units_bounds) (h_algebra_map : 0 ≤ h_decomp_weight) (h_compact_covering : 0 ≤ bool_prod_fin_succ2) (nonneg_6 : 0 ≤ h_decomp_data) (hKr : 0 ≤ bounded_kernel_set) (nonneg_bound : 0 ≤ h_decomp_data_2) (inverse_power_result : 0 ≤ h_weight_bound_10) (hUc : Uc ≤ U) (hU : h_embedding_eq_2 * Real.log 2 + h_extra_7 + h_weight_bound_9 + S * h_b_bound + h_decomp_5 ≤ Uc)
    (hKu : 0 ≤ h_b_bound) (h_nonneg_25 : 0 ≤ h_decomp_5) (h_nonneg_39 : 0 ≤ h_extra_7) (nonneg_3 : 0 ≤ h_weight_bound_9) (st : combined_hypothesis_type_with_grid w sc h η m f e A D R o ε) :
    ∃ st' : combined_hypothesis_type_with_grid w sc h η m f (increment_at e S) (A - 2 * S * θ)
        (D + A * h * weighted_entropy_sum_gap_condition_sieve_construction η m f S * Real.log 2 + S * bool_prod_fin_succ2 + h_decomp_data) (R + S * bounded_kernel_set + h_decomp_data_2) (o + S * modular_forms_units_bounds + h_weight_bound_10)
        (ε + S * h_decomp_weight + h_weight_bound_11),
      ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate A (wrapped_shifted_frequency_grid m f))) st.y lo Uc δ →
        zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate (A - 2 * S * θ) (wrapped_shifted_frequency_grid m f))) st'.y lo (Uc - S * h_b_bound - h_decomp_5)
          (δ + S * h_delta_eq_2 + term_smetkq) := by
  have nonvanishing_log_representation : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have map_r_eq_s : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  obtain ⟨eta_to_fourth, hsS⟩ := stepwise_state_construction h_special_eigenvector_2 hh hη he0 local_smoothness sieve_nonzero_cond sieve_card_bound hA hA1 hD0 hD hR h_o_nonneg ho hε0 hε remainder_containment h_algebra_map h_compact_covering nonneg_6
    hKr nonneg_bound inverse_power_result hUc hU hKu h_nonneg_25 nonneg_3 st S le_rfl
  have h_log_bound_42 : D + A * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f S - weighted_entropy_sum_gap_condition_sieve_construction η m f 0) * Real.log 2 + S * bool_prod_fin_succ2 + h_decomp_data ≤ h_decomp_data_3 := by
    have e1 := action_2 (m := m) (f := f) hh hη hA1 (le_refl S)
    have e2 : 0 ≤ h * weighted_entropy_sum_gap_condition_sieve_construction η m f S * Real.log 2 :=
      mul_nonneg (mul_nonneg hh (nonneg_boundary_bump_iteration hη S)) nonvanishing_log_representation.le
    linarith
  have h_nonvanishing_nonneg : 0 ≤ D + A * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f S - weighted_entropy_sum_gap_condition_sieve_construction η m f 0) * Real.log 2 + S * bool_prod_fin_succ2 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh)
      (sub_nonneg.2 (monotone_boundary_bump_iteration (m := m) (f := f) hη (Nat.zero_le S)))) nonvanishing_log_representation.le
    have := mul_nonneg map_r_eq_s h_compact_covering
    linarith
  obtain ⟨main_theorem_chain_2_main_implication_chains, h_unit_valuation⟩ := h_inductive_step (e 0) (iterate_boundary_bump e S) (A - 2 * (S : ℝ≥0) * θ)
    (D + A * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f S - weighted_entropy_sum_gap_condition_sieve_construction η m f 0) * Real.log 2 + S * bool_prod_fin_succ2) (R + S * bounded_kernel_set) (o + S * modular_forms_units_bounds)
    (ε + S * h_decomp_weight) (Uc - S * h_b_bound) (beta_T_bounds he0 sieve_card_bound S)
    ⟨by linarith [(sieve_card_bound 0 (Nat.zero_le m)).1], by linarith [(sieve_card_bound 0 (Nat.zero_le m)).2]⟩
    (tsub_le_self.trans hA1) h_nonvanishing_nonneg h_log_bound_42 hR (by have := mul_nonneg map_r_eq_s remainder_containment; linarith) ho
    (by have := mul_nonneg map_r_eq_s hKu; linarith) (by linarith) eta_to_fourth
  have h_apply : Function.update (iterate_boundary_bump e S) 0 (e 0) = increment_at e S := by
    funext j
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [increment_at, (show S ≠ 0 by omega).symm]
    · simp [increment_at, Function.update_apply, boundary_bump_explicit_form e hS1, hj0]
  rw [← h_apply]
  have hfin : D + A * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f S - weighted_entropy_sum_gap_condition_sieve_construction η m f 0) * Real.log 2 + S * bool_prod_fin_succ2 + h_decomp_data ≤
      D + A * h * weighted_entropy_sum_gap_condition_sieve_construction η m f S * Real.log 2 + S * bool_prod_fin_succ2 + h_decomp_data := by
    have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) (nonneg_boundary_bump_iteration (m := m) (f := f) hη 0)) nonvanishing_log_representation.le
    linarith
  obtain ⟨main_theorem_chain_3_main_implication_chains, h_matroid_closure_2⟩ := approximation_data_admissible_function_sieve.mono (D' := D + A * h * weighted_entropy_sum_gap_condition_sieve_construction η m f S * Real.log 2 + S * bool_prod_fin_succ2 + h_decomp_data)
    (R' := R + S * bounded_kernel_set + h_decomp_data_2) (o' := o + S * modular_forms_units_bounds + h_weight_bound_10) (ε' := ε + S * h_decomp_weight + h_weight_bound_11) hfin le_rfl le_rfl le_rfl main_theorem_chain_2_main_implication_chains
  refine ⟨main_theorem_chain_3_main_implication_chains, fun δ hδ => ?_⟩
  rw [h_matroid_closure_2]
  exact h_unit_valuation _ (hsS δ hδ)

end spectral_character_approximation.subexponential_matrix
