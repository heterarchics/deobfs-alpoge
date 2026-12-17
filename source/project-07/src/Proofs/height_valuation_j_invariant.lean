module
public import Proofs.valuation_properties
public import Proofs.height_valuation_bounds
public import Proofs.number_field_height_nat

@[expose] public section

namespace number_field_height_valuation_bounds

open NumberField IsDedekindDomain Real Module diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F]

private theorem valuation_nonunit_finite {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((FinitePlace.hasFiniteMulSupport hx).preimage (f := FinitePlace.mk) ?_).subset ?_
  · intro v _ w _ h
    exact FinitePlace.mk_eq_iff.mp h
  · intro v boolean_component_weight h
    have add_order_eq_n : valuation_log_at v x ≠ 0 := (valuation_nonzero_iff_number_field_height_valuation_bounds v hx).mpr boolean_component_weight
    have h1 : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    simp only [finite_place_formula_number_field_height_valuation_bounds v hx] at h
    exact (zpow_eq_one_iff_right₀ (by linarith) h1.ne').not.mpr (neg_ne_zero.mpr add_order_eq_n) h

private theorem height_one_spectrum_absnorm_nonneg (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal) := by
  apply log_nonneg
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le

private theorem j_invariant_vanishing_mod_ideal {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (reduction_coordinate_height_dichotomy : 6 ∣ n)
    (norm_sq_le_bound : (n : 𝓞 F) ∉ v.asIdeal) : valuation_log_at v (1728 : F) = 0 := by
  have h := valuation_of_divisor v norm_sq_le_bound (m := 1728) (k := 6)
    (Nat.dvd_trans (by norm_num) (pow_dvd_pow_of_dvd reduction_coordinate_height_dichotomy 6))
  exact_mod_cast h

private theorem valuation_j_div_1728_eq_j {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (reduction_coordinate_height_dichotomy : 6 ∣ n)
    (norm_sq_le_bound : (n : 𝓞 F) ∉ v.asIdeal) {j : F} (hj0 : j ≠ 0) :
    valuation_log_at v (j / 1728) = valuation_log_at v j := by
  have h := valuation_mul_valuation_height_bounds_5 v (x := 1728) (y := j / 1728) (by norm_num) (div_ne_zero hj0 (by norm_num))
  rwa [mul_div_cancel₀ _ (by norm_num : (1728 : F) ≠ 0), j_invariant_vanishing_mod_ideal reduction_coordinate_height_dichotomy norm_sq_le_bound, zero_add, eq_comm] at h

private theorem valuation_shift_1728 {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (reduction_coordinate_height_dichotomy : 6 ∣ n)
    (norm_sq_le_bound : (n : 𝓞 F) ∉ v.asIdeal) {j : F} (hj1 : j ≠ 1728) :
    valuation_log_at v (j / 1728 - 1) = valuation_log_at v (j - 1728) := by
  have hx1 : j / 1728 - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have h := valuation_mul_valuation_height_bounds_5 v (x := 1728) (y := j / 1728 - 1) (by norm_num) hx1
  rw [j_invariant_vanishing_mod_ideal reduction_coordinate_height_dichotomy norm_sq_le_bound, zero_add] at h
  rw [← h]
  congr 1
  field_simp

private theorem real_inequality_L_le_XL_over_k {L X : ℝ} {k : ℕ} (hk : 0 < k) (hL : 0 ≤ L) (hX : (k : ℝ) ≤ X) :
    L ≤ 1 / k * (X * L) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  calc L = 1 / k * (k * L) := by field_simp
    _ ≤ 1 / k * (X * L) := by gcongr

private theorem log_absNorm_upper_bound {j : F} (hj0 : j ≠ 0) (hj1 : j ≠ 1728) {n M : ℕ} (reduction_coordinate_height_dichotomy : 6 ∣ n)
    (hn : n ≠ 0) (hM : 0 < M) (v : HeightOneSpectrum (𝓞 F))
    (boolean_component_weight : v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1) :
    log (Ideal.absNorm v.asIdeal) ≤
      ((max (valuation_log_at v (n : F)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (good_reduction_set n j).indicator (fun w => log (Ideal.absNorm w.asIdeal)) v +
      (bounded_valuation_set n M j).indicator (fun w => log (Ideal.absNorm w.asIdeal)) v +
      1 / 3 * (((max (valuation_log_at v (j / 1728)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) +
      1 / 2 * (((max (valuation_log_at v (j / 1728 - 1)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) +
      1 / M * (((max (-valuation_log_at v (j / 1728)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  set L := log (Ideal.absNorm v.asIdeal)
  have hL : 0 ≤ L := height_one_spectrum_absnorm_nonneg v
  have hx0 : j / 1728 ≠ 0 := div_ne_zero hj0 (by norm_num)
  have hx1 : j / 1728 - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 : ∀ a : ℤ, 0 ≤ ((max a 0 : ℤ) : ℝ) * L := fun a =>
    mul_nonneg (by exact_mod_cast le_max_right a 0) hL
  have hE := Set.indicator_nonneg (s := good_reduction_set n j)
    (fun w _ => height_one_spectrum_absnorm_nonneg (F := F) w) v
  have hP := Set.indicator_nonneg (s := bounded_valuation_set n M j)
    (fun w _ => height_one_spectrum_absnorm_nonneg (F := F) w) v
  have quadratic_form_real_part_nonnegativity := h0 (valuation_log_at v (n : F))
  have ha0 := h0 (valuation_log_at v (j / 1728))
  have corollary_Q := h0 (valuation_log_at v (j / 1728 - 1))
  have hc0 := h0 (-valuation_log_at v (j / 1728))
  have analytic_equiv_property_implication := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) ha0
  have hb2 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) corollary_Q
  have hcM := mul_nonneg (one_div_nonneg.mpr hM'.le) hc0
  by_cases norm_sq_le_bound : (n : 𝓞 F) ∈ v.asIdeal
  · have h1 := valuation_of_nonunit_lower_bound v hn norm_sq_le_bound
    have h2 : L ≤ ((max (valuation_log_at v (n : F)) 0 : ℤ) : ℝ) * L := by
      rw [max_eq_left (by omega)]
      have : (1 : ℝ) ≤ valuation_log_at v (n : F) := by exact_mod_cast h1
      nlinarith
    linarith
  have h_val_lt_one_3 := valuation_j_div_1728_eq_j reduction_coordinate_height_dichotomy norm_sq_le_bound hj0
  have h_j_eq_comp := valuation_shift_1728 reduction_coordinate_height_dichotomy norm_sq_le_bound hj1
  have hab : valuation_log_at v (j / 1728) ≠ 0 ∨ valuation_log_at v (j / 1728 - 1) ≠ 0 := by
    rcases boolean_component_weight with boolean_component_weight | boolean_component_weight
    · exact Or.inl ((valuation_nonzero_iff_number_field_height_valuation_bounds v hx0).mpr boolean_component_weight)
    · exact Or.inr ((valuation_nonzero_iff_number_field_height_valuation_bounds v hx1).mpr boolean_component_weight)
  rcases lt_trichotomy (valuation_log_at v (j / 1728)) 0 with ha | ha | ha
  · by_cases aeval_homogeneous_scaling_span_integrality_transcendence : -valuation_log_at v (j / 1728) < M
    · have hmem : v ∈ bounded_valuation_set n M j := ⟨norm_sq_le_bound, by rw [← h_val_lt_one_3]; omega, by rw [← h_val_lt_one_3]; exact aeval_homogeneous_scaling_span_integrality_transcendence⟩
      rw [Set.indicator_of_mem hmem] at hP ⊢
      linarith
    · have key : L ≤ 1 / M * (((max (-valuation_log_at v (j / 1728)) 0 : ℤ) : ℝ) * L) := by
        apply real_inequality_L_le_XL_over_k hM hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (M : ℤ) ≤ -valuation_log_at v (j / 1728))
      linarith
  · have hb := hab.resolve_left (not_not.mpr ha)
    have hb1 : 0 < valuation_log_at v (j / 1728 - 1) :=
      lt_of_le_of_ne (valuation_nonneg_one_step_nonneg v ha.ge) (Ne.symm hb)
    by_cases hb2' : valuation_log_at v (j / 1728 - 1) = 1
    · have hmem : v ∈ good_reduction_set n j := ⟨norm_sq_le_bound, Or.inr (Or.inr (by rw [← h_j_eq_comp]; exact hb2'))⟩
      rw [Set.indicator_of_mem hmem] at hE ⊢
      linarith
    · have key : L ≤ 1 / 2 * (((max (valuation_log_at v (j / 1728 - 1)) 0 : ℤ) : ℝ) * L) := by
        apply real_inequality_L_le_XL_over_k (k := 2) (by norm_num) hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (2 : ℤ) ≤ valuation_log_at v (j / 1728 - 1))
      linarith
  · by_cases main_implication_one_holds_number_theoretic_transfer : valuation_log_at v (j / 1728) ≤ 2
    · have hmem : v ∈ good_reduction_set n j := by
        refine ⟨norm_sq_le_bound, ?_⟩
        rw [← h_val_lt_one_3]
        omega
      rw [Set.indicator_of_mem hmem] at hE ⊢
      linarith
    · have key : L ≤ 1 / 3 * (((max (valuation_log_at v (j / 1728)) 0 : ℤ) : ℝ) * L) := by
        apply real_inequality_L_le_XL_over_k (k := 3) (by norm_num) hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (3 : ℤ) ≤ valuation_log_at v (j / 1728))
      linarith

theorem height_upper_bound_number_field_height_valuation_bounds {j : F} (hj0 : j ≠ 0) (hj1 : j ≠ 1728) {n M : ℕ} (reduction_coordinate_height_dichotomy : 6 ∣ n) (hn : n ≠ 0)
    (hM : 0 < M) :
    normalized_varying_places_height (j / 1728) ≤ log n + (5 / 6 + 1 / M) * ht j + sum_abs_norms_div_degree (good_reduction_set n j) +
      sum_abs_norms_div_degree (bounded_valuation_set n M j) + 2 * log 1728 := by
  set x : F := j / 1728
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun w => log (Ideal.absNorm w.asIdeal)
  have hx0 : x ≠ 0 := div_ne_zero hj0 (by norm_num)
  have hx1 : x - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}
  have hS : S.Finite :=
    ((valuation_nonunit_finite hx0).union (valuation_nonunit_finite hx1)).subset
      fun v boolean_component_weight => boolean_component_weight
  set T := hS.toFinset
  have hST : S = (T : Set _) := hS.coe_toFinset.symm
  have h_normalized_height_2 : normalized_varying_places_height x = (∑ v ∈ T, L v) / finrank ℚ F := by
    unfold normalized_varying_places_height
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum L hS
  have h_inv_weight_sq : ∀ E : Set (HeightOneSpectrum (𝓞 F)), E ⊆ S →
      sum_abs_norms_div_degree E = (∑ v ∈ T, E.indicator L v) / finrank ℚ F := by
    intro E hE
    unfold sum_abs_norms_div_degree
    congr 1
    rw [finsum_mem_def]
    apply finsum_eq_sum_of_support_subset
    exact (Set.support_indicator_subset).trans (hST ▸ hE)
  have h_intro_51 : good_reduction_set n j ⊆ S := by
    rintro v ⟨norm_sq_le_bound, boolean_component_weight⟩
    have h_val_lt_one_3 := valuation_j_div_1728_eq_j reduction_coordinate_height_dichotomy norm_sq_le_bound hj0
    have h_j_eq_comp := valuation_shift_1728 reduction_coordinate_height_dichotomy norm_sq_le_bound hj1
    rcases boolean_component_weight with boolean_component_weight | boolean_component_weight | boolean_component_weight
    · exact Or.inl ((valuation_nonzero_iff_number_field_height_valuation_bounds v hx0).mp (by rw [h_val_lt_one_3, boolean_component_weight]; norm_num))
    · exact Or.inl ((valuation_nonzero_iff_number_field_height_valuation_bounds v hx0).mp (by rw [h_val_lt_one_3, boolean_component_weight]; norm_num))
    · exact Or.inr ((valuation_nonzero_iff_number_field_height_valuation_bounds v hx1).mp (by rw [h_j_eq_comp, boolean_component_weight]; norm_num))
  have h_weighted_homog_sum : bounded_valuation_set n M j ⊆ S := by
    rintro v ⟨norm_sq_le_bound, boolean_component_weight, -⟩
    have h_val_lt_one_3 := valuation_j_div_1728_eq_j reduction_coordinate_height_dichotomy norm_sq_le_bound hj0
    exact Or.inl ((valuation_nonzero_iff_number_field_height_valuation_bounds v hx0).mp (by rw [h_val_lt_one_3]; omega))
  have hsum : ∑ v ∈ T, L v ≤
      ∑ v ∈ T, ((max (valuation_log_at v (n : F)) 0 : ℤ) : ℝ) * L v +
      ∑ v ∈ T, (good_reduction_set n j).indicator L v +
      ∑ v ∈ T, (bounded_valuation_set n M j).indicator L v +
      1 / 3 * ∑ v ∈ T, ((max (valuation_log_at v x) 0 : ℤ) : ℝ) * L v +
      1 / 2 * ∑ v ∈ T, ((max (valuation_log_at v (x - 1)) 0 : ℤ) : ℝ) * L v +
      1 / M * ∑ v ∈ T, ((max (-valuation_log_at v x) 0 : ℤ) : ℝ) * L v := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v boolean_component_weight =>
      log_absNorm_upper_bound hj0 hj1 reduction_coordinate_height_dichotomy hn hM v ((hS.mem_toFinset).mp boolean_component_weight)
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : ∑ v ∈ T, ((max (valuation_log_at v (n : F)) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * log n := by
    rw [← log_height_nat_cast hn]
    exact positive_valuation_sum_bounded_by_log_height hn' T
  have h2 : ∑ v ∈ T, ((max (valuation_log_at v x) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht x := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact positive_valuation_sum_bounded_by_log_height hx0 T
  have h3 : ∑ v ∈ T, ((max (valuation_log_at v (x - 1)) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht (x - 1) := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact positive_valuation_sum_bounded_by_log_height hx1 T
  have h4 : ∑ v ∈ T, ((max (-valuation_log_at v x) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht x := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact negative_valuation_sum_bounded_by_log_height hx0 T
  have h_a4_ne_zero := mul_le_mul_of_nonneg_left h4 (one_div_nonneg.mpr hM'.le)
  have hE : ∑ v ∈ T, (good_reduction_set n j).indicator L v =
      sum_abs_norms_div_degree (good_reduction_set n j) * finrank ℚ F := by
    rw [h_inv_weight_sq _ h_intro_51, div_mul_cancel₀ _ hd.ne']
  have hP : ∑ v ∈ T, (bounded_valuation_set n M j).indicator L v =
      sum_abs_norms_div_degree (bounded_valuation_set n M j) * finrank ℚ F := by
    rw [h_inv_weight_sq _ h_weighted_homog_sum, div_mul_cancel₀ _ hd.ne']
  have hsub := ht_sub_one_bound x
  have hmid : normalized_varying_places_height x ≤ log n + sum_abs_norms_div_degree (good_reduction_set n j) +
      sum_abs_norms_div_degree (bounded_valuation_set n M j) + (1 / 3 + 1 / M) * ht x + 1 / 2 * (ht x + log 2) := by
    rw [h_normalized_height_2, div_le_iff₀ hd]
    have h_g3_fixed := mul_le_mul_of_nonneg_left hsub hd.le
    nlinarith
  have log_height_division_bound : ht x ≤ ht j + log 1728 := by
    have h := ht_div_nat_upper_bound_number_field_height_valuation_bounds_3 j (n := 1728) (by norm_num)
    push_cast at h
    exact h
  have hc : (0 : ℝ) ≤ 5 / 6 + 1 / M := by positivity
  have hmul := mul_le_mul_of_nonneg_left log_height_division_bound hc
  have h_div_lt_val : 1 / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM']
    exact_mod_cast hM
  have h_last_bound : (0 : ℝ) ≤ log 1728 := log_nonneg (by norm_num)
  have h_bound_69 := mul_le_mul_of_nonneg_right h_div_lt_val h_last_bound
  have nonvanishing_log_representation : 3 * log 2 ≤ log 1728 := by
    have h := log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 3 ≤ 1728)
    rwa [log_pow] at h
  nlinarith

end number_field_height_valuation_bounds
