module
public import Proofs.step_count_height_bounds
public import Proofs.tensor_solution_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.step_function_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.lattice_approximation_constructions

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

private theorem exp_step_bracket {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  have h1 : ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) < Real.log (μ / h) / η := by
    push_cast; linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
  have h2 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Int.le_ceil (Real.log (μ / h) / η)]
  have obtain_component : 0 < μ / h := div_pos hμ hh
  constructor
  · have e : ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η < Real.log (μ / h) := by
      have := mul_lt_mul_of_pos_right h1 hη
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have := Real.exp_lt_exp.mpr e
    rw [Real.exp_log obtain_component] at this
    calc h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < h * (μ / h) :=
          mul_lt_mul_of_pos_left this hh
      _ = μ := by field_simp
  · have e : Real.log (μ / h) ≤ (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η := by
      have := mul_le_mul_of_nonneg_right h2 hη.le
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have := Real.exp_le_exp.mpr e
    rw [Real.exp_log obtain_component] at this
    calc μ = h * (μ / h) := by field_simp
      _ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) :=
          mul_le_mul_of_nonneg_left this hh.le

private theorem step_function_measurable_step_function_properties_3 (P : grid_function_type) (h η : ℝ) (j : ℕ) : Measurable (P.iterative_join h η j) := by
  unfold grid_function_type.iterative_join
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem step_function_positive_arg (P : grid_function_type) {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    P.iterative_join h η j μ = P j (⌈Real.log (μ / h) / η⌉ - 1) := by
  unfold grid_function_type.iterative_join; rw [ite_eq_left hμ]

private theorem step_function_nonpos_eq_bot (P : grid_function_type) {μ : ℝ} (hμ : μ ≤ 0) (j : ℕ) : P.iterative_join h η j μ = 0 := by
  unfold grid_function_type.iterative_join; rw [ite_eq_right (not_lt.mpr hμ)]

private theorem step_function_bounded_step_function_properties_3 (P : grid_function_type) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.iterative_join h η j μ ≤ B := by
  unfold grid_function_type.iterative_join; split_ifs
  · exact hB _ _
  · exact zero_le

private theorem step_function_admissible (P : grid_function_type) (m : ℕ) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B)
    (hanti : ∀ j k, P (j + 1) k ≤ P j k) (hz : ∀ j k, m ≤ j → P j k = 0) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop m (P.iterative_join h η) := by
  refine ⟨step_function_measurable_step_function_properties_3 P h η, ⟨B, step_function_bounded_step_function_properties_3 P B hB⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold grid_function_type.iterative_join; split_ifs
    · exact hanti _ _
    · exact le_refl _
  · funext μ
    simp only [grid_function_type.iterative_join, Pi.zero_apply, hz _ _ hj, ite_self]

private theorem exp_monotone_scaled (hh : 0 < h) (hη : 0 < η) {x y : ℝ} (hxy : x ≤ y) :
    h * Real.exp (x * η) ≤ h * Real.exp (y * η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hη.le)) hh.le

private theorem step_index_characterization (hh : 0 < h) (hη : 0 < η) {μ : ℝ} {k : ℤ}
    (h1 : h * Real.exp (k * η) < μ) (h2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ exponential_interval_set h η k₀ ↔ index_in_range η k₀ k := by
  unfold exponential_interval_set index_in_range
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · by_contra hk
      have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast (by omega : k + 1 ≤ k₀)
      linarith [exp_monotone_scaled hh hη hk']
    · by_contra hk
      have hk' : (log_two_over_eta_ceil η : ℝ) ≤ k := by exact_mod_cast (by omega : log_two_over_eta_ceil η ≤ k)
      linarith [exp_monotone_scaled hh hη hk']
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · have : (k₀ : ℝ) ≤ k := by exact_mod_cast hA
      linarith [exp_monotone_scaled hh hη this]
    · have : (k : ℝ) + 1 ≤ log_two_over_eta_ceil η := by exact_mod_cast (by omega : k + 1 ≤ log_two_over_eta_ceil η)
      linarith [exp_monotone_scaled hh hη this]

private theorem kernel_bounded_by_one_step_function_properties_3 (i j : ℕ) (k : ℤ) : sieve_construction_estimates.op_a r η k₀ i j k ≤ 1 := by
  unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact Real.toNNReal_le_one.mpr (by linarith)

private theorem kernel_vanishes_large_j (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    sieve_construction_estimates.op_a r η k₀ i j k = 0 := by
  unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
  have h0 : 1 - ((i : ℝ) + j) / r ≤ 0 := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [sub_nonpos, le_div_iff₀ hr']
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  split_ifs <;> first
      | rfl
      | exact Real.toNNReal_eq_zero.mpr h0
      | (exfalso; omega)

private theorem kernel_antitone_j (i j : ℕ) (k : ℤ) :
    sieve_construction_estimates.op_a r η k₀ i (j + 1) k ≤ sieve_construction_estimates.op_a r η k₀ i j k := by
  unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact Real.toNNReal_le_toNNReal (by push_cast; gcongr; linarith)

private theorem nonzero_kernel_implies_condition (hN : large_params_struct h η β r k₀) (i j : ℕ) {k : ℤ} (hk : sieve_construction_estimates.op_a r η k₀ i j k ≠ 0) :
    index_in_range η k₀ k := by
  have hE : 0 < log_two_over_eta_ceil η := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hN.h_eta_pos_4)
  have := hN.k_nonpositive
  unfold sieve_construction_estimates.op_a at hk
  unfold index_in_range
  split_ifs at hk with h1 h2 <;> first
      | exact absurd rfl hk
      | exact ⟨by omega, h1.2⟩
      | exact ⟨h2.1, by omega⟩

private theorem index_range_bound_step_function_properties_3 (hN : large_params_struct h η β r k₀) {k : ℤ} (hk : exponential_in_beta_band h η β k) : 0 < k ∧ k < log_two_over_eta_ceil η := by
  obtain ⟨h1, h2⟩ := hk
  have hh := hN.h_pos
  have hη := hN.h_eta_pos_4
  have hβ := hN.beta_bound_4
  have beta_ne_zero := hN.beta_pos_x
  unfold scaled_height at h1 h2
  unfold exponential_scale at h2
  have e1 : 0 < (k : ℝ) * η := by
    by_contra hc
    push Not at hc
    have := Real.exp_le_exp.mpr hc
    rw [Real.exp_zero] at this
    nlinarith [mul_le_mul_of_nonneg_left this hh.le]
  have e2 : Real.exp (((k : ℝ) + 1) * η) < 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hh.le]
  have eval_rename_sum_inr_eq_aeval_map : ((k : ℝ) + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt two_pos).mpr e2
  have bounded_rational_projection_from_linear_map : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).mpr eval_rename_sum_inr_eq_aeval_map
  have bounded_height_and_index_main_implication : (k : ℝ) + 1 < (log_two_over_eta_ceil η : ℝ) := lt_of_lt_of_le bounded_rational_projection_from_linear_map (Int.le_ceil _)
  have nonzero_weight_existence_main_implication_chains_2 : k + 1 < log_two_over_eta_ceil η := by exact_mod_cast bounded_height_and_index_main_implication
  have h_weight : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith
  exact ⟨by exact_mod_cast h_weight, by omega⟩

private theorem max_plus_scaled_max_le_scaled_max {r x y : ℝ} (hr : 1 ≤ r) (hx : x ≤ 1) (hy : r * y = r * x - 1) :
    max x 0 + r * max y 0 ≤ r * max x 0 := by
  rcases le_or_gt x 0 with h1 | h1 <;> rcases le_or_gt y 0 with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; simp
  · nlinarith
  · rw [max_eq_left h1.le, max_eq_right h2]; nlinarith
  · rw [max_eq_left h1.le, max_eq_left h2.le]; nlinarith

private theorem opaque_fn_plus_r_times_succ_le_r_times (hr : 1 ≤ r) (i j : ℕ) (k : ℤ) :
    sieve_construction_estimates.linear_decay_profile r i j k + (r : ℝ≥0) * sieve_construction_estimates.linear_decay_profile r i (j + 1) k ≤ (r : ℝ≥0) * sieve_construction_estimates.linear_decay_profile r i j k := by
  unfold sieve_construction_estimates.linear_decay_profile
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal', Real.coe_toNNReal']
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  refine max_plus_scaled_max_le_scaled_max hr1 (by linarith) ?_
  push_cast
  field_simp
  ring

private theorem conditional_selector_bounded_by_one (i j : ℕ) (k : ℤ) : conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k ≤ 1 := by
  unfold conditional_selector
  split_ifs <;> first
      | exact kernel_bounded_by_one_step_function_properties_3 i j k
      | exact le_refl _
      | exact zero_le

private theorem conditional_weight_function_bounded_by_two_r (i j : ℕ) (k : ℤ) :
    conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k ≤ 2 * (r : ℝ≥0) := by
  unfold conditional_weight_function
  split_ifs
  · calc (r : ℝ≥0) * sieve_construction_estimates.op_a r η k₀ i j k ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (kernel_bounded_by_one_step_function_properties_3 i j k) zero_le
      _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
  · exact_mod_cast Nat.sub_le (2 * r) j
  · exact zero_le
  · exact zero_le

private theorem conditional_selector_vanishes_for_large_j (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k = 0 := by
  unfold conditional_selector
  split_ifs <;> first
      | rfl
      | exact kernel_vanishes_large_j hr i hj k
      | (exfalso; omega)

private theorem conditional_weight_function_vanishes_for_large_j (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k = 0 := by
  unfold conditional_weight_function
  split_ifs <;> first
      | rfl
      | rw [kernel_vanishes_large_j hr i hj k, mul_zero]
      | (exfalso; omega)

private theorem conditional_selector_antitone_in_j (i j : ℕ) (k : ℤ) :
    conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) (j + 1) k ≤ conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k := by
  unfold conditional_selector
  split_ifs <;> first
      | exact kernel_antitone_j i j k
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)

private theorem conditional_weight_function_antitone_in_j (i j : ℕ) (k : ℤ) :
    conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) (j + 1) k ≤ conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k := by
  unfold conditional_weight_function
  split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (kernel_antitone_j i j k) zero_le
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact_mod_cast (by omega : 2 * r - (j + 1) ≤ 2 * r - j)

private theorem nonzero_implies_condition_on_k_step_function_properties_3_2 (hN : large_params_struct h η β r k₀) (i j : ℕ) {k : ℤ}
    (hk : conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k ≠ 0) : index_in_range η k₀ k := by
  unfold conditional_selector at hk
  split_ifs at hk <;> first
      | exact absurd rfl hk
      | exact nonzero_kernel_implies_condition hN i j hk
      | assumption

private theorem nonzero_implies_condition_on_k_step_function_properties_3_3 (hN : large_params_struct h η β r k₀) (i j : ℕ) {k : ℤ}
    (hk : conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k ≠ 0) : index_in_range η k₀ k := by
  unfold conditional_weight_function at hk
  split_ifs at hk <;> first
      | exact absurd rfl hk
      | exact nonzero_kernel_implies_condition hN i j (right_ne_zero_of_mul hk)
      | assumption

private theorem conditional_selector_plus_shifted_weight_le_weight (hN : large_params_struct h η β r k₀) (i j : ℕ) (k : ℤ) :
    conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k + conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) (j + 1) k ≤
      conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k := by
  unfold conditional_selector conditional_weight_function
  by_cases hI : exponential_in_beta_band h η β k
  · simp only [ite_eq_left hI]
    obtain ⟨transition_matrix_existence, from_membership⟩ := index_range_bound_step_function_properties_3 hN hI
    have e : ∀ m, sieve_construction_estimates.op_a r η k₀ i m k = sieve_construction_estimates.linear_decay_profile r i m k := fun m => by
      unfold sieve_construction_estimates.op_a; rw [ite_eq_left ⟨transition_matrix_existence.le, from_membership⟩]
    simp only [e]
    exact opaque_fn_plus_r_times_succ_le_r_times hN.h_r_ge_one_2 i j k
  · simp only [ite_eq_right hI]
    split_ifs <;> first
      | exact le_refl _
      | (exfalso; omega)
      | exact_mod_cast (by omega : 1 + (2 * r - (j + 1)) ≤ 2 * r - j)
      | (rw [add_zero]; exact_mod_cast (by omega : 1 ≤ 2 * r - j))
      | simp

private theorem nonzero_coefficient_index_bounds (hN : large_params_struct h η β r k₀) {lo : ℝ} {p : ℕ}
    (h_log_ratio : lo ≤ h * Real.exp (k₀ * η))
    (complex_structure_sq : ∀ μ ∈ exponential_interval_set h η k₀, μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p) (P : grid_function_type)
    (hP : ∀ j k, P j k ≠ 0 → index_in_range η k₀ k)
    (j : ℕ) (μ : ℝ) (kernel_nonzero_2 : P.iterative_join h η j μ ≠ 0) : lo < μ ∧ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p := by
  have hμ : 0 < μ := by
    by_contra hc
    exact kernel_nonzero_2 (step_function_nonpos_eq_bot P (not_lt.mp hc) j)
  rw [step_function_positive_arg P hμ] at kernel_nonzero_2
  obtain ⟨t1, t2⟩ := exp_step_bracket hN.h_pos hN.h_eta_pos_4 hμ
  have hw : μ ∈ exponential_interval_set h η k₀ := (step_index_characterization hN.h_pos hN.h_eta_pos_4 t1 t2).mpr (hP _ _ kernel_nonzero_2)
  have hw1 : h * Real.exp (k₀ * η) < μ := hw.1
  exact ⟨lt_of_le_of_lt h_log_ratio hw1, complex_structure_sq μ hw⟩

theorem existence_of_lattice_with_bounded_coefficients (hN : large_params_struct h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * scaled_height h ≤ p * lo) (hrn : r ≤ n) (h_log_ratio : lo ≤ h * Real.exp (k₀ * η))
    (complex_structure_sq : ∀ μ ∈ exponential_interval_set h η k₀, μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p) (i : ℕ) :
    ∃ L : tensor_parameter_structure p n, (L.a : ℝ) = scaled_height h ∧ L.lo = lo ∧ L.integral_closure_level_bounds = r ∧
      L.b = (conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i)).iterative_join h η ∧
      L.c = (conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i)).iterative_join h η ∧
      measurable_set_condition_lattice_approximation_constructions L (exponential_interval_set h η k₀) ∧ ∀ j μ, (L.c j μ : ℝ) ≤ 2 * r := by
  have hh := hN.h_pos
  have hη := hN.h_eta_pos_4
  have hr : 0 < r := hN.h_r_ge_one_2
  have ha0 : 0 < scaled_height h := by unfold scaled_height; positivity
  have hac : (((scaled_height h).toNNReal : ℝ≥0) : ℝ) = scaled_height h := Real.coe_toNNReal _ ha0.le
  refine ⟨{
      a := (scaled_height h).toNNReal
      lo := lo
      integral_closure_level_bounds := r
      b := (conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i)).iterative_join h η
      c := (conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i)).iterative_join h η
      a_pos := Real.toNNReal_pos.mpr ha0
      lo_ge_two := hlo
      lo_lower_bound := by rw [hac]; exact hp
      valuation_le_n := hrn
      valuation_growth_b := step_function_admissible _ r 1 (conditional_selector_bounded_by_one i) (conditional_selector_antitone_in_j i) (fun j k hj => conditional_selector_vanishes_for_large_j hr i hj k)
      truncated_sequence_prop := step_function_admissible _ r (2 * (r : ℝ≥0)) (conditional_weight_function_bounded_by_two_r i) (conditional_weight_function_antitone_in_j i)
        (fun j k hj => conditional_weight_function_vanishes_for_large_j hr i hj k)
      b_le_one := step_function_bounded_step_function_properties_3 _ 1 (conditional_selector_bounded_by_one i)
      h_mu_support := nonzero_coefficient_index_bounds hN h_log_ratio complex_structure_sq _ (nonzero_implies_condition_on_k_step_function_properties_3_2 hN i)
      support_interval_cond := nonzero_coefficient_index_bounds hN h_log_ratio complex_structure_sq _ (nonzero_implies_condition_on_k_step_function_properties_3_3 hN i)
      b_plus_c_le_c := fun j μ => by
        unfold grid_function_type.iterative_join
        split_ifs
        · exact conditional_selector_plus_shifted_weight_le_weight hN i j _
        · simp }, hac, rfl, rfl, rfl, rfl, ⟨measurableSet_Ioc, ?_⟩, ?_⟩
  · intro j μ hμ
    dsimp only at hμ ⊢
    simp only [large_mu_set, Set.mem_ofPred_eq, not_le, hac] at hμ
    unfold scaled_height at hμ
    rcases le_or_gt μ 0 with hμ0 | hμ0
    · rw [step_function_nonpos_eq_bot _ hμ0]
      have norm_sq_bound_6 : μ ∉ exponential_interval_set h η k₀ := fun hw => by
        have hw1 : h * Real.exp (k₀ * η) < μ := hw.1
        linarith [mul_pos hh (Real.exp_pos (k₀ * η))]
      rw [ite_eq_right fun hc => norm_sq_bound_6 hc.2]
    · rw [step_function_positive_arg _ hμ0]
      obtain ⟨t1, t2⟩ := exp_step_bracket hh hη hμ0
      have hnI : ¬ exponential_in_beta_band h η β (⌈Real.log (μ / h) / η⌉ - 1) := fun hI => by
        have hI1 := hI.1
        unfold scaled_height at hI1
        nlinarith [hN.beta_bound_4]
      have hiff := step_index_characterization (k₀ := k₀) hh hη t1 t2
      unfold conditional_selector
      rw [ite_eq_right hnI]
      by_cases hW : index_in_range η k₀ (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [ite_eq_left hW]
        by_cases hj : j < r <;> simp [hj, hiff.mpr hW]
      · rw [ite_eq_right hW, ite_eq_right fun hc => hW (hiff.mp hc.2)]
  · intro j μ
    dsimp only
    exact_mod_cast step_function_bounded_step_function_properties_3 _ (2 * (r : ℝ≥0)) (conditional_weight_function_bounded_by_two_r i) j μ

end spectral_character_approximation.main_sieve_estimate.step_function_properties
