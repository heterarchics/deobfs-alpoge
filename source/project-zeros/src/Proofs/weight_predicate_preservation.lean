module
public import Proofs.ratio_step_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem weight_preservation_under_construction (hN : large_params_struct h η β r k₀) {ω : grid_function_type} (hω : ω.valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η)) {l : ℕ} (hl : l ≤ ceiling_step_count β r) :
    (scaled_map_function h η β r ω l).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := by
  have hh := hN.h_pos
  have hr := hN.h_r_ge_one_2
  have hz : ∀ j k, ω j k = 0 → scaled_map_function h η β r ω l j k = 0 := fun j k h0 => by
    rw [ratio_term_properties.eq_toNNReal_opaque, h0]
    exact ratio_term_properties.opaque_function_at_zero_toNNReal hh l k
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => hz j k (hω.2.2.1 j k hj),
    fun j k kernel_nonzero_2 => hω.2.2.2 j k fun h0 => kernel_nonzero_2 (hz j k h0)⟩
  · simp only [ratio_term_properties.eq_toNNReal_opaque]
    exact ratio_term_properties.opaque_function_monotone hh hr hl _ (hω.1 k hj)
  · rw [ratio_term_properties.eq_toNNReal_opaque]
    exact ratio_term_properties.opaque_function_toNNReal_bound hh hr l _ (hω.2.1 j k)

theorem predicate_preservation_via_indexed_construction (hN : large_params_struct h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ ceiling_step_count β r) :
    (conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := by
  have hh := hN.h_pos
  have hr := hN.h_r_ge_one_2
  have hω := ratio_term_properties.indexed_property_holds hN i
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · simp only [conditional_transform]
    by_cases h1 : exponential_in_beta_band h η β k
    · simp only [ite_eq_left h1, ratio_term_properties.eq_scaled]
      exact ratio_term_properties.opaque_function_monotone hh hr hl _ (hω.1 k hj)
    · by_cases h2 : index_in_range η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j₂ < r
        · simp only [ite_eq_left h3, ite_eq_left (lt_of_le_of_lt hj h3), le_refl]
        · simp only [ite_eq_right h3, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, le_refl]
  · simp only [conditional_transform]
    by_cases h1 : exponential_in_beta_band h η β k
    · simp only [ite_eq_left h1, ratio_term_properties.eq_scaled]
      exact ratio_term_properties.opaque_function_toNNReal_bound hh hr l _ (hω.2.1 j k)
    · by_cases h2 : index_in_range η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        split_ifs
        · exact ratio_term_properties.nnreal_ratio_le_one hN
        · exact zero_le_one
      · simp only [ite_eq_right h1, ite_eq_right h2, zero_le_one]
  · simp only [conditional_transform]
    by_cases h1 : exponential_in_beta_band h η β k
    · simp only [ite_eq_left h1, ratio_term_properties.eq_scaled, hω.2.2.1 j k hj]
      exact ratio_term_properties.opaque_function_at_zero_toNNReal hh l k
    · have hj' : ¬j < r := by omega
      simp only [ite_eq_right h1, ite_eq_right hj', ite_self]
  · simp only [conditional_transform] at kernel_nonzero_2
    by_cases h1 : exponential_in_beta_band h η β k
    · simp only [ite_eq_left h1, ratio_term_properties.eq_scaled] at kernel_nonzero_2
      refine hω.2.2.2 j k fun h0 => kernel_nonzero_2 ?_
      rw [h0]
      exact ratio_term_properties.opaque_function_at_zero_toNNReal hh l k
    · by_cases h2 : index_in_range η k₀ k
      · exact h2
      · simp only [ite_eq_right h1, ite_eq_right h2] at kernel_nonzero_2
        exact absurd rfl kernel_nonzero_2

theorem predicate_preservation_via_alternate_construction (hN : large_params_struct h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ ceiling_step_count β r) :
    (main_approximation_existence h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := by
  have hω := ratio_term_properties.indexed_property_holds hN i
  have hρ : (0 : ℝ≥0) < total_step_count β r := by
    have := hN.h_r_ge_one_2
    have h0 : 0 < total_step_count β r := by unfold total_step_count; omega
    exact_mod_cast h0
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · have hw := hω.1 k hj
    simp only [main_approximation_existence, conditional_selector, conditional_weight_function]
    by_cases h1 : exponential_in_beta_band h η β k
    · simp only [ite_eq_left h1]
      gcongr
    · by_cases h2 : index_in_range η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j₂ < r
        · simp only [ite_eq_left h3, ite_eq_left (lt_of_le_of_lt hj h3), mul_one]
          gcongr
        · simp only [ite_eq_right h3, mul_zero, add_zero, zero_div, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero, zero_div, le_refl]
  · simp only [main_approximation_existence, conditional_selector, conditional_weight_function]
    rw [div_le_one hρ]
    by_cases h1 : exponential_in_beta_band h η β k
    · simp only [ite_eq_left h1]
      have hw := hω.2.1 j k
      calc _ ≤ ((ceiling_step_count β r - l : ℕ) : ℝ≥0) + r :=
            add_le_add (mul_le_of_le_one_right zero_le hw) (mul_le_of_le_one_right zero_le hw)
        _ ≤ total_step_count β r := by exact_mod_cast (by unfold total_step_count; omega : ceiling_step_count β r - l + r ≤ total_step_count β r)
    · by_cases h2 : index_in_range η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j < r
        · simp only [ite_eq_left h3, mul_one]
          exact_mod_cast (by unfold total_step_count; omega : ceiling_step_count β r - l + (2 * r - j) ≤ total_step_count β r)
        · simp only [ite_eq_right h3, mul_zero, add_zero, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero, zero_le]
  · simp only [main_approximation_existence, conditional_selector, conditional_weight_function]
    by_cases h1 : exponential_in_beta_band h η β k
    · simp only [ite_eq_left h1, hω.2.2.1 j k hj, mul_zero, add_zero, zero_div]
    · have hj' : ¬j < r := by omega
      simp only [ite_eq_right h1, ite_eq_right hj', ite_self, mul_zero, add_zero, zero_div]
  · by_contra hc
    apply kernel_nonzero_2
    have hz : sieve_construction_estimates.op_a r η k₀ i j k = 0 := by
      by_contra h0
      exact hc (hω.2.2.2 j k h0)
    have hW : ¬index_in_range η k₀ k := hc
    simp only [main_approximation_existence, conditional_selector, conditional_weight_function, hz, ite_eq_right hW, mul_zero, add_zero, zero_div, ite_self]

theorem predicate_preservation_of (hN : large_params_struct h η β r k₀) {l : ℕ} (hl : l ≤ ceiling_step_count β r) : (exponential_nilpotent h η β r l).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := by
  have hh := hN.h_pos
  have hr := hN.h_r_ge_one_2
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hθ := ratio_term_properties.nonneg_ratio_term_properties hN
  refine ⟨fun k ν₁ ν₂ hν => ?_, fun ν k => ?_, fun ν k hν => ?_, fun ν k kernel_nonzero_2 => ?_⟩
  · simp only [exponential_nilpotent]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (ν₁ : ℝ) ≤ ν₂ := by exact_mod_cast hν
      have hb : max 0 (1 - (ν₂ : ℝ) / r) ≤ max 0 (1 - (ν₁ : ℝ) / r) := max_le_max le_rfl (by gcongr)
      linarith [ratio_term_properties.monotone_in_b_ratio_term_properties hh hr hl (exponential_scale h η k) hb]
    · exact le_rfl
  · simp only [exponential_nilpotent]
    split_ifs
    · have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
        max_le zero_le_one (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ν) hr0.le])
      calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
            (by linarith [ratio_term_properties.calculate_ratio_term_upper_bound (β := β) hh hr l (exponential_scale h η k) (le_max_left 0 _) hb1])
        _ = 1 := Real.toNNReal_one
    · exact zero_le_one
  · simp only [exponential_nilpotent]
    split_ifs
    · have hb : max 0 (1 - (ν : ℝ) / r) = 0 :=
        max_eq_left (by rw [sub_nonpos, one_le_div hr0]; exact_mod_cast hν)
      rw [hb, mul_zero, ratio_term_properties.ratio_term_vanishes_at_zero l (ratio_term_properties.positive_ratio_term_properties_4 hh k), Real.toNNReal_eq_zero]
      linarith
    · rfl
  · simp only [exponential_nilpotent] at kernel_nonzero_2
    split_ifs at kernel_nonzero_2 with hk
    · obtain ⟨⟨h0, h1⟩, -⟩ := ratio_term_properties.index_range_and_property hN hk
      exact ⟨le_trans hN.k_nonpositive h0, h1⟩
    · exact absurd rfl kernel_nonzero_2

theorem sum_decomposition_of_construction (hN : large_params_struct h η β r k₀) (ω : grid_function_type) (j : ℕ) (k : ℤ) :
    ∑ l : Fin (ceiling_step_count β r + 1), (scaled_map_function h η β r ω l j k : ℝ) = ∑ l : Fin (ceiling_step_count β r + 1), (normalized_level_factor β r l : ℝ) * ω j k := by
  have hh := hN.h_pos
  have hr := hN.h_r_ge_one_2
  have h_log_f : ∀ l : Fin (ceiling_step_count β r + 1), (l : ℕ) ≤ ceiling_step_count β r := fun l => by have := l.2; omega
  have e1 : ∀ l : Fin (ceiling_step_count β r + 1),
      (scaled_map_function h η β r ω l j k : ℝ) = calculate_ratio_term h β r (ω j k) (r * ω j k) l (exponential_scale h η k) := fun l => by
    rw [ratio_term_properties.eq_toNNReal_opaque, Real.coe_toNNReal _ (ratio_term_properties.ratio_term_nonnegativity hh hr (h_log_f l) _ (NNReal.coe_nonneg _))]
  have e2 : ∀ l : Fin (ceiling_step_count β r + 1),
      ((normalized_level_factor β r l : ℝ≥0) : ℝ) * ω j k = ((ceiling_step_count β r : ℝ) - (l : ℕ) + r) / total_step_count β r * ω j k := fun l => by
    have hc : ((ceiling_step_count β r - (l : ℕ) + r : ℕ) : ℝ) = (ceiling_step_count β r : ℝ) - (l : ℕ) + r := by
      rw [Nat.cast_add, Nat.cast_sub (h_log_f l)]
    rw [normalized_level_factor, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, hc]
  rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_congr rfl fun l _ => e2 l]
  exact ratio_term_properties.sum_identity_linear hh hr _ _

theorem difference_from_baseline_equals (hN : large_params_struct h η β r k₀) {ω : grid_function_type} (hω : ∀ j k, ω j k ≤ 1) {i : ℕ}
    (heq : ∀ j k, sieve_construction_estimates.exp_approximation_condition η β k → ω j k = sieve_construction_estimates.linear_decay_profile r i j k) {l : ℕ} (hl : l ≤ ceiling_step_count β r) (j : ℕ) (k : ℤ) :
    Real.toNNReal ((scaled_map_function h η β r ω l j k : ℝ) - fractional_weight β r) = exponential_nilpotent h η β r l (i + j) k ∧
      Real.toNNReal ((conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l j k : ℝ) - fractional_weight β r) = exponential_nilpotent h η β r l (i + j) k := by
  have hh := hN.h_pos
  have hr := hN.h_r_ge_one_2
  have hθ := ratio_term_properties.nonneg_ratio_term_properties hN
  by_cases hk : exponential_in_beta_band h η β k
  · obtain ⟨⟨h0, h1⟩, h_ball_bound_2⟩ := ratio_term_properties.index_range_and_property hN hk
    have hom : ((sieve_construction_estimates.linear_decay_profile r i j k : ℝ≥0) : ℝ) = max 0 (1 - ((i + j : ℕ) : ℝ) / r) := by
      simp only [sieve_construction_estimates.linear_decay_profile, Real.coe_toNNReal']
      push_cast
      exact max_comm _ _
    have op_a_eq_proj : sieve_construction_estimates.op_a r η k₀ i j k = sieve_construction_estimates.linear_decay_profile r i j k := by
      simp only [sieve_construction_estimates.op_a]
      exact ite_eq_left (show 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ from ⟨h0, h1⟩)
    constructor
    · rw [ratio_term_properties.eq_toNNReal_opaque, Real.coe_toNNReal _ (ratio_term_properties.ratio_term_nonnegativity hh hr hl _ (NNReal.coe_nonneg _)),
        heq j k h_ball_bound_2, hom]
      simp only [exponential_nilpotent, ite_eq_left hk]
    · simp only [conditional_transform, ite_eq_left hk, ratio_term_properties.eq_scaled]
      rw [Real.coe_toNNReal _ (ratio_term_properties.ratio_term_nonnegativity hh hr hl _ (NNReal.coe_nonneg _)), op_a_eq_proj, hom]
      simp only [exponential_nilpotent, ite_eq_left hk]
  · have hPc : exponential_nilpotent h η β r l (i + j) k = 0 := by simp only [exponential_nilpotent, ite_eq_right hk]
    rw [hPc]
    constructor
    · rw [Real.toNNReal_eq_zero, sub_nonpos, ratio_term_properties.eq_toNNReal_opaque,
        Real.coe_toNNReal _ (ratio_term_properties.ratio_term_nonnegativity          hh hr hl _ (NNReal.coe_nonneg _))]
      exact ratio_term_properties.complement_index_upper_bound hN hk (NNReal.coe_nonneg  _) (by exact_mod_cast hω j k)
    · rw [Real.toNNReal_eq_zero, sub_nonpos]
      simp only [conditional_transform, ite_eq_right hk]
      split_ifs
      · rw [Real.coe_toNNReal']
        exact max_le (ratio_term_properties.ratio_le                 hN) hθ
      · simpa using hθ
      · simpa using hθ

theorem lower_bound_on_main_sieve_estimate (hN : large_params_struct h η β r k₀) {l ν : ℕ} {k : ℤ} (hν : (ν : ℝ) ≤ β * r / 20)
    (hl : (l : ℝ) ≤ β * ceiling_step_count β r / 20) (hk : scaled_height h * (1 - β / 20) ≤ h * Real.exp (k * η))
    (hk' : exponential_scale h η k ≤ scaled_height h * (1 + β / 20)) : β / 70 ≤ (exponential_nilpotent h η β r l ν k : ℝ) := by
  have hh := hN.h_pos; have hr := hN.h_r_ge_one_2; have hβ := hN.beta_pos_x; have hβ' := hN.beta_bound_4
  have hη := hN.h_eta_pos_4
  have ha := ratio_term_properties.positive_ratio_term_properties_2 hh
  have hρ := ratio_term_properties.positive_ratio_term_properties_3 (β := β) hr
  have hD : 0 < 3 * scaled_height h * (total_step_count β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) hρ
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have r_nonneg : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have h_last_bound_3 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have h_deriv_intbl : exponential_in_beta_band h η β k :=
    ⟨le_trans (mul_le_mul_of_nonneg_left (by linarith) ha.le) hk,
      le_trans hk' (mul_le_mul_of_nonneg_left (by linarith) ha.le)⟩
  have h_scaled_height_bound : scaled_height h * (1 - β / 20) ≤ exponential_scale h η k :=
    le_trans hk (by unfold exponential_scale; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le)
  have h_nu_prop : (ν : ℝ) / r ≤ β / 20 := by rw [div_le_iff₀ hr0]; linarith
  have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
    max_le zero_le_one (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ν) hr0.le])
  have h_max_lower_bound : 1 - β / 20 ≤ max 0 (1 - (ν : ℝ) / r) := le_max_of_le_right (by linarith)
  have h_tensor_sum_zero : fractional_weight β r * (3 * scaled_height h * total_step_count β r) = (2 - β / 2) * ceiling_step_count β r * scaled_height h := by
    unfold fractional_weight
    rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt (by linarith))]
    ring
  simp only [exponential_nilpotent, ite_eq_left h_deriv_intbl, Real.coe_toNNReal']
  refine le_trans ?_ (le_max_left _ _)
  rw [le_sub_iff_add_le]
  unfold calculate_ratio_term
  rw [le_div_iff₀ hD]
  generalize max 0 (1 - (ν : ℝ) / r) = b at hb1 h_max_lower_bound ⊢
  have h_embedding_prop_2 : scaled_height h * (1 - β / 20) ≤ scaled_height h * b := mul_le_mul_of_nonneg_left h_max_lower_bound ha.le
  have cast_nat_mul : scaled_height h * b ≤ scaled_height h := mul_le_of_le_one_right ha.le hb1
  have h_add_pow_bound := mul_pos ha hβ
  have card_lower_bound_4 : scaled_height h * (1 - β / 4) ≤
      max 0 (6 * min (scaled_height h * b) (exponential_scale h η k) - 3 * scaled_height h * b - 2 * exponential_scale h η k) := by
    refine le_trans ?_ (le_max_right _ _)
    rcases le_total (scaled_height h * b) (exponential_scale h η k) with hm | hm
    · rw [min_eq_left hm]; linarith
    · rw [min_eq_right hm]; linarith
  generalize max 0 (6 * min (scaled_height h * b) (exponential_scale h η k) - 3 * scaled_height h * b - 2 * exponential_scale h η k) = T at card_lower_bound_4 ⊢
  have hs : 0 ≤ (ceiling_step_count β r : ℝ) / 2 - l := by nlinarith [mul_le_mul_of_nonneg_right hβ' r_nonneg]
  have e1 : scaled_height h * (1 - β / 4) * ((ceiling_step_count β r : ℝ) / 2 - l) ≤ T * ((ceiling_step_count β r : ℝ) / 2 - l) :=
    mul_le_mul_of_nonneg_right card_lower_bound_4 hs
  have e2 : 0 ≤ scaled_height h * ceiling_step_count β r * (b - (1 - β / 20)) := mul_nonneg (mul_nonneg ha.le r_nonneg) (by linarith)
  have eval_rename_sum_inr_eq_aeval_map : 0 ≤ scaled_height h * r * (b - (1 - β / 20)) := mul_nonneg (mul_nonneg ha.le hr0.le) (by linarith)
  have bounded_rational_projection_from_linear_map : scaled_height h * l ≤ scaled_height h * (β * ceiling_step_count β r / 20) := mul_le_mul_of_nonneg_left hl ha.le
  have bounded_height_and_index_main_implication : 0 ≤ scaled_height h * β * l := mul_nonneg (mul_nonneg ha.le hβ.le) h_last_bound_3
  have nonzero_weight_existence_main_implication_chains_2 : scaled_height h * r * β ≤ scaled_height h * r * (1 / 20) := mul_le_mul_of_nonneg_left hβ' (mul_nonneg ha.le hr0.le)
  have h_weight : 0 ≤ scaled_height h * β * ceiling_step_count β r := mul_nonneg (mul_nonneg ha.le hβ.le) r_nonneg
  have opaque_ten_hypothesis_implication_chain : 0 ≤ scaled_height h * r := mul_nonneg ha.le hr0.le
  have h_factorization_3 : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by unfold total_step_count; push_cast; ring
  rw [h_factorization_3] at h_tensor_sum_zero ⊢
  linarith

theorem product_lower_bound_by_construction (hN : large_params_struct h η β r k₀) (i : ℕ) (l : Fin (ceiling_step_count β r + 1)) (j : ℕ) (k : ℤ) :
    normalized_level_factor β r l * sieve_construction_estimates.op_a r η k₀ i j k ≤ main_approximation_existence h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l j k := by
  have hω := ratio_term_properties.indexed_property_holds hN i
  rw [normalized_level_factor, div_mul_eq_mul_div]
  simp only [main_approximation_existence, conditional_selector, conditional_weight_function]
  refine div_le_div_of_nonneg_right ?_ zero_le
  by_cases h1 : exponential_in_beta_band h η β k
  · simp only [ite_eq_left h1, Nat.cast_add, add_mul, le_refl]
  · by_cases h2 : index_in_range η k₀ k
    · simp only [ite_eq_right h1, ite_eq_left h2]
      by_cases hj : j < r
      · simp only [ite_eq_left hj, mul_one]
        calc ((ceiling_step_count β r - (l : ℕ) + r : ℕ) : ℝ≥0) * sieve_construction_estimates.op_a r η k₀ i j k ≤ ((ceiling_step_count β r - (l : ℕ) + r : ℕ) : ℝ≥0) :=
              mul_le_of_le_one_right zero_le (hω.2.1 j k)
          _ ≤ _ := by
              rw [← Nat.cast_add]
              exact_mod_cast (by omega : ceiling_step_count β r - (l : ℕ) + r ≤ ceiling_step_count β r - (l : ℕ) + (2 * r - j))
      · simp only [ite_eq_right hj, hω.2.2.1 j k (by omega), mul_zero, add_zero, le_refl]
    · have hz : sieve_construction_estimates.op_a r η k₀ i j k = 0 := by
        by_contra h0
        exact h2 (hω.2.2.2 j k h0)
      simp only [ite_eq_right h1, ite_eq_right h2, hz, mul_zero, add_zero, le_refl]

end spectral_character_approximation.main_sieve_estimate

