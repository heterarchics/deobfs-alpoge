module

public import Proofs.clipped_linear_map
public import Proofs.shifted_step_cost
import Proofs.lattice_valuation_measure
import Proofs.joint_measure_shifts
import Proofs.step_convolution_properties
import Proofs.step_measure_moments
import Proofs.matroid_filtration_valuation
import Proofs.lattice_truncation
import Proofs.step_function_matrix_poly

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.clipped_linear_map_construction

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem squared_function_as_sum_of_indicators {κ : ℝ} (hκ : 0 < κ) {b pair_relation_def : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * pair_relation_def) (θ x : ℝ) :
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

theorem squared_distance_formula_clipped_linear_map_construction (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    {b pair_relation_def : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * pair_relation_def) (θ : ℝ) (q : ℕ) :
    norm_from_origin (compose_with_clipped_linear c g hg hκ b pair_relation_def θ q) ^ 2 = q * weighted_sum_of_multiples pair_relation_def b (shifted_step_sequence c κ pair_relation_def θ) := by
  set x : step_function_structure_entropy_decomposition_determinant (M.Sub (Fin q)) := c.truncation_submodule g hg q with hx
  haveI : MeasureTheory.IsFiniteMeasure (step_function_structure_entropy_decomposition_determinant.joint_step_measure x x) := (step_function_structure_entropy_decomposition_determinant.exists_product_measure_from_steps x x).choose_spec.1
  haveI : MeasureTheory.IsFiniteMeasure x.pushforward_measure := by unfold step_function_structure_entropy_decomposition_determinant.pushforward_measure; infer_instance
  have hmeas : Measurable (clipped_linear_map κ b pair_relation_def θ) := (clipped_linear_map_is_valid hκ b pair_relation_def θ).1.measurable
  rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, compose_with_clipped_linear, step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.comp_equals_map,
    MeasureTheory.integral_map hmeas.aemeasurable (continuous_pow 2).aestronglyMeasurable]
  simp_rw [squared_function_as_sum_of_indicators hκ hb h_ceil_bound_13 θ]
  rw [MeasureTheory.integral_finset_sum _ fun i _ =>
    ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul _]
  unfold weighted_sum_of_multiples
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator_const _ measurableSet_Ici,
    step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, smul_eq_mul, mul_one, finite_strict_complete_distance.val_unfold]
  have reduce_polynomial_identity_to_S : x.step (κ * ((i : ℝ) - pair_relation_def - θ)) = (c.step (κ * ((i : ℝ) - pair_relation_def - θ))).truncation_submodule g q :=
    step_function_props.step_eval_eq _ _
  rw [reduce_polynomial_identity_to_S, matrix_step_filtration_foundations.integral_element_structure.degree_of_group_action _ hg]
  simp only [shifted_step_sequence]
  ring

theorem sqrt_sum_bound_by_sqrt_product (hM : M.top_val = 1) (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b pair_relation_def : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * pair_relation_def) {θ : ℝ} (hθ : 0 ≤ θ) (theta_shift_ne_zero : θ < b) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (add_zero_to_composed_map c g hg hκ b pair_relation_def θ q) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) ≤
        √(q : ℝ) * (√(weighted_sum_of_multiples pair_relation_def b (shifted_step_sequence c κ pair_relation_def θ)) + ε q) := by
  refine ⟨fun _ => 0, tendsto_const_nhds, fun q _ => ?_⟩
  rw [add_zero, ← Real.sqrt_mul (Nat.cast_nonneg q)]
  have hd : dist (add_zero_to_composed_map c g hg hκ b pair_relation_def θ q) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) = norm_from_origin (compose_with_clipped_linear c g hg hκ b pair_relation_def θ q) := by
    rw [dist_comm]
    exact dist_op_right _ _
  rw [hd]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (squared_distance_formula_clipped_linear_map_construction c hg hκ hb h_ceil_bound_13 θ q).le)

end spectral_character_approximation.arithmetic_geometry_heights.clipped_linear_map_construction
