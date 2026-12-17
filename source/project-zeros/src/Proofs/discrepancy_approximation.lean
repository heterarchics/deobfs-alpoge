module

public import Proofs.floor_shift_function
public import Proofs.clipped_linear_map
public import Proofs.lattice_valuation_measure
public import Proofs.joint_measure_shifts
public import Proofs.step_convolution_properties
public import Proofs.step_measure_moments
public import Proofs.matroid_filtration_valuation
public import Proofs.normed_cone_structure
public import Proofs.lattice_truncation
public import Proofs.rank_filtration_monotone
public import Proofs.step_function_matrix_poly

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.squared_discrepancy_step_function

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space spectral_character_approximation.arithmetic_geometry_heights.clipped_linear_map_construction spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem squared_clipped_linear_as_indicator_sum {κ : ℝ} (hκ : 0 < κ) {b pair_relation_def : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * pair_relation_def) (θ x : ℝ) :
    clipped_linear_map κ b pair_relation_def θ x ^ 2 = ∑ i ∈ multiples_up_to_bound pair_relation_def b, (2 * (i : ℝ) * b - (b : ℝ) ^ 2) *
      (Set.Ici (κ * ((i : ℝ) - pair_relation_def - θ))).indicator (fun _ => (1 : ℝ)) x := by
  obtain ⟨state_pair_type_def, hK⟩ := h_ceil_bound_13
  have corollary_Q : (0 : ℝ) < b := by exact_mod_cast hb
  have h_div_eq_auto : 2 * pair_relation_def / b = state_pair_type_def := by rw [hK]; exact Nat.mul_div_cancel_left state_pair_type_def (by omega)
  have k_div_r_nonneg : (state_pair_type_def : ℝ) * b = 2 * (pair_relation_def : ℝ) := by
    have : ((2 * pair_relation_def : ℕ) : ℝ) = ((b * state_pair_type_def : ℕ) : ℝ) := by rw [hK]
    push_cast at this; linarith
  have hinj : Set.InjOn (· * b) (Finset.Icc 1 (2 * pair_relation_def / b) : Set ℕ) := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega) h
  unfold multiples_up_to_bound
  have h_card_icc : Finset.Icc 1 state_pair_type_def = Finset.Ico 1 (state_pair_type_def + 1) := by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [Finset.sum_image hinj, h_div_eq_auto, h_card_icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  set y : ℝ := x / κ + pair_relation_def + θ with hy
  set m : ℝ := min (max y 0) (2 * (pair_relation_def : ℝ)) with hm
  set k : ℤ := ⌊m / b⌋ with hk
  have hm0 : 0 ≤ m := le_min (le_max_right _ _) (by positivity)
  have h_abs_m_eq : m ≤ 2 * (pair_relation_def : ℝ) := min_le_right _ _
  have transition_matrix_existence : 0 ≤ k := Int.floor_nonneg.2 (div_nonneg hm0 corollary_Q.le)
  have h_log_le_sub_one_2 : k ≤ state_pair_type_def := by
    rw [hk, Int.floor_le_iff]
    have : m / b ≤ state_pair_type_def := by rw [div_le_iff₀ corollary_Q]; linarith
    push_cast; linarith
  have equivariant_data : clipped_linear_map κ b pair_relation_def θ x = b * k := rfl
  have key : ∀ t ∈ Finset.range state_pair_type_def, (2 * (((1 + t) * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2) *
      (Set.Ici (κ * ((((1 + t) * b : ℕ) : ℝ) - pair_relation_def - θ))).indicator (fun _ => (1 : ℝ)) x =
      if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0 := by
    intro t ht
    have weighted_sum_bound_sieve_approximation_implications : t < state_pair_type_def := Finset.mem_range.1 ht
    have hc0 : (0 : ℝ) < ((1 + t : ℕ) : ℝ) * b := by positivity
    have hcR : ((1 + t : ℕ) : ℝ) * b ≤ 2 * (pair_relation_def : ℝ) := by
      rw [← k_div_r_nonneg]
      have : ((1 + t : ℕ) : ℝ) ≤ state_pair_type_def := by exact_mod_cast (by omega : 1 + t ≤ state_pair_type_def)
      exact mul_le_mul_of_nonneg_right this corollary_Q.le
    have hiff : x ∈ Set.Ici (κ * ((((1 + t) * b : ℕ) : ℝ) - pair_relation_def - θ)) ↔ (t : ℤ) < k := by
      rw [Set.mem_Ici]
      have e1 : κ * ((((1 + t) * b : ℕ) : ℝ) - pair_relation_def - θ) ≤ x ↔ ((1 + t : ℕ) : ℝ) * b ≤ y := by
        rw [hy]
        push_cast
        constructor
        · intro h
          have := (le_div_iff₀ hκ).2 (by linarith : ((1 + (t : ℝ)) * b - pair_relation_def - θ) * κ ≤ x)
          linarith
        · intro h
          have h' : (1 + (t : ℝ)) * b - pair_relation_def - θ ≤ x / κ := by linarith
          have := (le_div_iff₀ hκ).1 h'
          linarith
      have e2 : (t : ℤ) < k ↔ ((1 + t : ℕ) : ℝ) * b ≤ m := by
        rw [hk, Int.lt_iff_add_one_le, Int.le_floor, le_div_iff₀ corollary_Q]
        push_cast
        constructor <;> intro h <;> linarith
      have eval_rename_sum_inr_eq_aeval_map : ((1 + t : ℕ) : ℝ) * b ≤ m ↔ ((1 + t : ℕ) : ℝ) * b ≤ y := by
        rw [hm, le_min_iff, le_max_iff]
        constructor
        · rintro ⟨h | h, -⟩
          · exact h
          · linarith
        · intro h
          exact ⟨Or.inl h, hcR⟩
      rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
    by_cases h : (t : ℤ) < k
    · rw [Set.indicator_of_mem (hiff.2 h), if_pos h]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (fun hx => h (hiff.1 hx)), if_neg h]
      ring
  rw [Finset.sum_congr rfl key]
  set mk_pair_from_group_elem : ℕ := k.toNat with main_result_q_submodule_and_formal_series
  have h_weighted_sum_bound : (mk_pair_from_group_elem : ℤ) = k := Int.toNat_of_nonneg transition_matrix_existence
  have pair_le_auto_prop : mk_pair_from_group_elem ≤ state_pair_type_def := by omega
  rw [← Finset.sum_range_add_sum_Ico _ pair_le_auto_prop]
  have h1 : ∑ t ∈ Finset.range mk_pair_from_group_elem, (if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0) =
      ∑ t ∈ Finset.range mk_pair_from_group_elem, ((((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2) :=
    Finset.sum_congr rfl fun t ht => if_pos (by have := Finset.mem_range.1 ht; omega)
  have h2 : ∑ t ∈ Finset.Ico mk_pair_from_group_elem state_pair_type_def, (if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun t ht => if_neg (by have := (Finset.mem_Ico.1 ht).1; omega)
  rw [h1, h2, add_zero, Finset.sum_range_sub (fun t : ℕ => ((t : ℝ) * b) ^ 2) mk_pair_from_group_elem, equivariant_data]
  have : ((mk_pair_from_group_elem : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast h_weighted_sum_bound
  rw [this]
  push_cast
  ring

theorem floor_shift_functions_agree_on_interval {κ : ℝ} (hκ : 0 < κ) {b pair_relation_def : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * pair_relation_def) {θ a : ℝ}
    (h0 : -κ * ((pair_relation_def : ℝ) + θ) ≤ a) (h1 : a < κ * ((pair_relation_def : ℝ) + b - θ)) :
    floor_shift_function κ b pair_relation_def θ a = clipped_linear_map κ b pair_relation_def θ a := by
  obtain ⟨state_pair_type_def, hK⟩ := h_ceil_bound_13
  have corollary_Q : (0 : ℝ) < b := by exact_mod_cast hb
  have k_div_r_nonneg : (b : ℝ) * state_pair_type_def = 2 * (pair_relation_def : ℝ) := by
    have : ((2 * pair_relation_def : ℕ) : ℝ) = ((b * state_pair_type_def : ℕ) : ℝ) := by rw [hK]
    push_cast at this
    linarith
  unfold floor_shift_function clipped_linear_map
  set y : ℝ := a / κ + pair_relation_def + θ with hy
  have hy0 : 0 ≤ y := by
    have : -((pair_relation_def : ℝ) + θ) ≤ a / κ := by
      rw [le_div_iff₀ hκ]
      linarith
    linarith
  have hy1 : y < 2 * (pair_relation_def : ℝ) + b := by
    have : a / κ < (pair_relation_def : ℝ) + b - θ := by
      rw [div_lt_iff₀ hκ]
      linarith
    linarith
  rw [max_eq_left hy0]
  rcases le_or_gt y (2 * (pair_relation_def : ℝ)) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h.le]
    have hR : 2 * (pair_relation_def : ℝ) / b = state_pair_type_def := by
      rw [← k_div_r_nonneg]
      field_simp
    have hfl : ⌊y / b⌋ = ⌊2 * (pair_relation_def : ℝ) / b⌋ := by
      rw [hR, Int.floor_natCast, Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ corollary_Q]
        push_cast
        linarith
      · rw [div_lt_iff₀ corollary_Q]
        push_cast
        linarith
    rw [hfl]

theorem squared_discrepancy_equals_weighted_sum (hM : M.top_val = 1) (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b pair_relation_def : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * pair_relation_def) {θ : ℝ} (hθ : 0 ≤ θ) (theta_shift_ne_zero : θ < b)
    (htop : ∀ x ≤ -κ * ((pair_relation_def : ℝ) - b), c.step x = integral_element_structure.const ⊤)
    (hbot : ∀ x > κ * ((pair_relation_def : ℝ) - b), c.step x = integral_element_structure.const ⊥) (q : ℕ) :
    norm_from_origin (evaluated_family_in_kernel c g hg hκ b pair_relation_def θ q) ^ 2 = q * weighted_sum_of_multiples pair_relation_def b (fun i => c.step (κ * ((i : ℝ) - pair_relation_def - θ))) := by
  set x : step_function_structure_entropy_decomposition_determinant (M.Sub (Fin q)) := c.truncation_submodule g hg q with hx
  haveI : MeasureTheory.IsFiniteMeasure (step_function_structure_entropy_decomposition_determinant.joint_step_measure x x) := (step_function_structure_entropy_decomposition_determinant.exists_product_measure_from_steps x x).choose_spec.1
  haveI : MeasureTheory.IsFiniteMeasure x.pushforward_measure := by unfold step_function_structure_entropy_decomposition_determinant.pushforward_measure; infer_instance
  have corollary_Q : (0 : ℝ) < b := by exact_mod_cast hb
  have reduce_polynomial_identity_to_S : ∀ y, x.step y = (c.step y).truncation_submodule g q := fun y => step_function_props.step_eval_eq _ _
  have hlo : -κ * ((pair_relation_def : ℝ) + θ) ≤ -κ * ((pair_relation_def : ℝ) - b) := by nlinarith [mul_nonneg hκ.le hθ]
  have hhi : κ * ((pair_relation_def : ℝ) + b - θ) > κ * ((pair_relation_def : ℝ) - b) := by
    nlinarith [mul_pos hκ (by linarith : (0 : ℝ) < 2 * b - θ)]
  have ideal_restriction_norm_bound : x.pushforward_measure.real (Set.Iio (-κ * ((pair_relation_def : ℝ) + θ))) = 0 := by
    rw [step_function_structure_entropy_decomposition_determinant.real_iio_eq_total_minus_step, finite_strict_complete_distance.val_unfold, reduce_polynomial_identity_to_S, htop _ hlo, matrix_step_filtration_foundations.integral_element_structure.degree_of_group_action _ hg, integral_element_structure.const_step_size_eq_norm_S, finite_strict_complete_distance.rank_top_formula,
      finite_strict_complete_distance.entropy_sub_fintype_card, Fintype.card_fin, Fintype.card_unit, hM]
    ring
  have h_pow_bound_20 : x.pushforward_measure.real (Set.Ici (κ * ((pair_relation_def : ℝ) + b - θ))) = 0 := by
    rw [step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, finite_strict_complete_distance.val_unfold, reduce_polynomial_identity_to_S, hbot _ hhi, matrix_step_filtration_foundations.integral_element_structure.degree_of_group_action _ hg, integral_element_structure.const_step_size_eq_norm_S, finite_strict_complete_distance.rank_bot_zero,
      mul_zero]
  have h_ideal_membership_2 : x.pushforward_measure (Set.Iio (-κ * ((pair_relation_def : ℝ) + θ)) ∪ Set.Ici (κ * ((pair_relation_def : ℝ) + b - θ))) = 0 :=
    MeasureTheory.measure_union_null
      ((MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1 ideal_restriction_norm_bound)
      ((MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1 h_pow_bound_20)
  have hnot : ∀ᵐ a ∂x.pushforward_measure, a ∉ Set.Iio (-κ * ((pair_relation_def : ℝ) + θ)) ∪ Set.Ici (κ * ((pair_relation_def : ℝ) + b - θ)) := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using h_ideal_membership_2
  have hae : ∀ᵐ a ∂x.pushforward_measure, floor_shift_function κ b pair_relation_def θ a ^ 2 = clipped_linear_map κ b pair_relation_def θ a ^ 2 := by
    filter_upwards [hnot] with a ha
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ici, not_or, not_lt] at ha
    rw [floor_shift_functions_agree_on_interval hκ hb h_ceil_bound_13 ha.1 (not_le.1 ha.2)]
  have hmeas : Measurable (floor_shift_function κ b pair_relation_def θ) := (floor_shift_property hκ b pair_relation_def θ).1.measurable
  rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, evaluated_family_in_kernel, step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.comp_equals_map,
    MeasureTheory.integral_map hmeas.aemeasurable (continuous_pow 2).aestronglyMeasurable,
    MeasureTheory.integral_congr_ae hae]
  simp_rw [squared_clipped_linear_as_indicator_sum hκ hb h_ceil_bound_13 θ]
  rw [MeasureTheory.integral_finset_sum _ fun i _ =>
    ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul _]
  unfold weighted_sum_of_multiples
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator_const _ measurableSet_Ici,
    step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, smul_eq_mul, mul_one, finite_strict_complete_distance.val_unfold, reduce_polynomial_identity_to_S, matrix_step_filtration_foundations.integral_element_structure.degree_of_group_action _ hg]
  beta_reduce
  ring

end spectral_character_approximation.arithmetic_geometry_heights.squared_discrepancy_step_function

namespace spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem sqrt_sum_bound_by_sqrt_product (hM : M.top_val = 1) (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b pair_relation_def : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * pair_relation_def) {θ : ℝ} (hθ : 0 ≤ θ) (theta_shift_ne_zero : θ < b)
    (htop : ∀ x ≤ -κ * ((pair_relation_def : ℝ) - b), c.step x = integral_element_structure.const ⊤)
    (hbot : ∀ x > κ * ((pair_relation_def : ℝ) - b), c.step x = integral_element_structure.const ⊥) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (swap_sum_components c g hg hκ b pair_relation_def θ q) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) ≤
        √(q : ℝ) * (√(weighted_sum_of_multiples pair_relation_def b (fun i => c.step (κ * ((i : ℝ) - pair_relation_def - θ)))) + ε q) := by
  refine ⟨fun _ => 0, tendsto_const_nhds, fun q _ => ?_⟩
  rw [add_zero, ← Real.sqrt_mul (Nat.cast_nonneg q)]
  have hd : dist (swap_sum_components c g hg hκ b pair_relation_def θ q) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) = norm_from_origin (evaluated_family_in_kernel c g hg hκ b pair_relation_def θ q) := by
    rw [dist_comm]
    exact dist_op_right _ _
  rw [hd]
  exact (le_abs_self _).trans
    (Real.abs_le_sqrt (spectral_character_approximation.arithmetic_geometry_heights.squared_discrepancy_step_function.squared_discrepancy_equals_weighted_sum hM c hg hκ hb h_ceil_bound_13 hθ theta_shift_ne_zero htop hbot q).le)

end spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds
