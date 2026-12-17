module

public import Proofs.cone_error_bound
public import Proofs.entropy_bilinear_form_identities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.row_update_energy_increment
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller additive_combinatorics_sieve.Cone

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a c : ℕ → ℝ → ℝ≥0}

omit [Fact (Nat.Prime p)] in
private theorem sum_difference_upper_bound (hk : 1 ≤ N.card) (m : ℕ) (μ : ℝ) :
    (cone_defect_term N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * ((a m μ - c m μ : ℝ≥0) : ℝ) := by
  unfold cone_defect_term
  simp only [Pi.sub_apply, Finset.sum_const, nsmul_eq_mul]
  set D : ℝ := ((a m μ - c m μ : ℝ≥0) : ℝ) with hD
  have hD0 : 0 ≤ D := NNReal.coe_nonneg _
  have transition_matrix_existence : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have opaque_X_property_from_group_data : N.card * (2 * min D μ - D) - 2 * μ ≤ N.card * D := by
    rcases le_or_gt 0 μ with h | h
    · have : 2 * min D μ - D ≤ D := by have := min_le_left D μ; linarith
      nlinarith
    · have hm : min D μ = μ := min_eq_right (by linarith)
      rw [hm]
      have h1 : (1 : ℝ) ≤ N.card := by exact_mod_cast hk
      nlinarith
  rcases le_total 0 (N.card * (2 * min D μ - D) - 2 * μ) with h | h
  · rw [Real.coe_toNNReal _ h]; exact opaque_X_property_from_group_data
  · rw [Real.toNNReal_of_nonpos h]; simp only [NNReal.coe_zero]; positivity

omit [Fact (Nat.Prime p)] in
private theorem cardinality_inequality_row_update_energy_increment (hk : 3 ≤ N.card) {homogeneous_approximation lo hi : ℝ} (m : ℕ) (μ : ℝ) (b_le_approximation : (a m μ : ℝ) ≤ homogeneous_approximation)
    (hca : c m μ ≤ a m μ)
    (sieve_nonzero_cond : (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ homogeneous_approximation) :
    N.card * lo * (a m μ : ℝ) - homogeneous_approximation ^ 2 ≤
      lo * ((((∑ _v ∈ N, (a m μ + c m μ)) - cone_defect_term N ((fun _ => a) - fun _ => c) m μ) / 2 : ℝ≥0) : ℝ) +
        (cone_defect_term N ((fun _ => a) - fun _ => c) m μ : ℝ) * ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) := by
  have from_membership : 1 ≤ N.card := by omega
  have h_ker_finrank_eq : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have coeff_le_a : (c m μ : ℝ) ≤ a m μ := by exact_mod_cast hca
  have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
  have hsum : ((∑ _v ∈ N, (a m μ + c m μ) : ℝ≥0) : ℝ) = N.card * ((a m μ : ℝ) + c m μ) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  by_cases hd : (a m μ : ℝ) - c m μ = 0
  · have hac : a m μ = c m μ := by
      have : (a m μ : ℝ) = c m μ := by linarith
      exact_mod_cast this
    have hG : cone_defect_term N ((fun _ => a) - fun _ => c) m μ = 0 := by
      have h := sum_difference_upper_bound (N := N) (a := a) (c := c) from_membership m μ
      rw [hac, tsub_self, NNReal.coe_zero, mul_zero] at h
      exact_mod_cast le_antisymm h (NNReal.coe_nonneg _)
    rw [hG, tsub_zero, NNReal.coe_zero, zero_mul, add_zero, NNReal.coe_div, hsum, hac]
    have hB : 0 ≤ homogeneous_approximation ^ 2 := sq_nonneg _
    norm_num
    nlinarith
  · obtain ⟨⟨twelve_sum_le_mu, obtain_component⟩, moller_column_decomposition, modular_difference_expression_derivative⟩ := sieve_nonzero_cond hd
    have hμ0 : 0 < μ := lt_of_lt_of_le hlo twelve_sum_le_mu
    set D : ℝ := (a m μ : ℝ) - c m μ with hD
    have hdc_2 : ((a m μ - c m μ : ℝ≥0) : ℝ) = D := NNReal.coe_sub hca
    have h_degree_eq_2 : 2 * μ ≤ N.card * D := by
      have h_k_pos : (0 : ℝ) < N.card := by linarith
      rw [div_le_iff₀ h_k_pos] at moller_column_decomposition
      linarith
    have hG : (cone_defect_term N ((fun _ => a) - fun _ => c) m μ : ℝ) = N.card * D - 2 * μ := by
      unfold cone_defect_term
      simp only [Pi.sub_apply, Finset.sum_const, nsmul_eq_mul]
      rw [hdc_2, min_eq_left modular_difference_expression_derivative]
      rw [Real.coe_toNNReal _ (by nlinarith)]
      ring
    have h_dim_bound_6 : cone_defect_term N ((fun _ => a) - fun _ => c) m μ ≤ ∑ _v ∈ N, (a m μ + c m μ) := by
      rw [← NNReal.coe_le_coe, hG, hsum]
      nlinarith
    have exists_orthogonal_nilpotent_element : ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) = lo := by
      rw [min_eq_left (Real.toNNReal_le_toNNReal twelve_sum_le_mu), Real.coe_toNNReal _ hlo.le]
    rw [exists_orthogonal_nilpotent_element, NNReal.coe_div, NNReal.coe_sub h_dim_bound_6, hG, hsum]
    norm_num
    have valuation_bound_10 : lo * μ ≤ homogeneous_approximation ^ 2 := by nlinarith
    nlinarith

private theorem measurable_set_construction_row_update_energy_increment : MeasurableSet (open_interval_one_to_p p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (property_of_base_function (p := p)).1.1

private theorem integrable_sign_function {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ} (hfb : ∀ μ, (f μ : ℝ) ≤ B) :
    Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ)) (inverse_measure_on_Ico p) := by
  have := additive_combinatorics_sieve.frobenius_energy_measure.is_finite_measure_frobenius_energy_measure (p := p)
  have hm : Measurable fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) := (hf.indicator measurable_set_construction_row_update_energy_increment).coe_nnreal_real
  refine Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall fun μ => ?_)
  have h0 : (0 : ℝ) ≤ additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ := NNReal.coe_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]; exact hfb μ
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, NNReal.coe_zero]
    exact (NNReal.coe_nonneg _).trans (hfb μ)

private theorem product_integrability_row_update_energy_increment {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (hfb : ∀ μ, (f μ : ℝ) ≤ B) (hgb : ∀ μ, (g μ : ℝ) ≤ C) :
    Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ) (inverse_measure_on_Ico p) := by
  have := additive_combinatorics_sieve.frobenius_energy_measure.is_finite_measure_frobenius_energy_measure (p := p)
  have hm : Measurable fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ :=
    ((hf.indicator measurable_set_construction_row_update_energy_increment).coe_nnreal_real).mul ((hg.indicator measurable_set_construction_row_update_energy_increment).coe_nnreal_real)
  have hB : 0 ≤ B := (NNReal.coe_nonneg _).trans (hfb 0)
  have hC : 0 ≤ C := (NNReal.coe_nonneg _).trans (hgb 0)
  refine Integrable.of_bound hm.aestronglyMeasurable (B * C) (Filter.Eventually.of_forall fun μ => ?_)
  have h1 : (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) ≤ B := by
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]; exact hfb μ
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, hB]
  have h2 : (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) ≤ C := by
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]; exact hgb μ
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, hC]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul h1 h2 (NNReal.coe_nonneg _) hB

omit [Fact (Nat.Prime p)] in
private theorem measurable_sum_difference (ha : ∀ m, Measurable (a m)) (hc : ∀ m, Measurable (c m)) (m : ℕ) :
    Measurable (cone_defect_term N ((fun _ => a) - fun _ => c) m) := by
  unfold cone_defect_term
  simp only [Pi.sub_apply]
  have hd : Measurable fun μ => ((a m μ - c m μ : ℝ≥0) : ℝ) := ((ha m).sub (hc m)).coe_nnreal_real
  fun_prop

omit [Fact (Nat.Prime p)] in
private theorem measurable_half_sum_minus_diff (ha : ∀ m, Measurable (a m)) (hc : ∀ m, Measurable (c m)) (m : ℕ) :
    Measurable fun μ => ((∑ _v ∈ N, (a m μ + c m μ)) - cone_defect_term N ((fun _ => a) - fun _ => c) m μ) / 2 := by
  have hg := measurable_sum_difference (N := N) ha hc m
  have hs : Measurable fun μ => ∑ _v ∈ N, (a m μ + c m μ) :=
    Finset.measurable_sum N fun _ _ => (ha m).add (hc m)
  exact (hs.sub hg).div_const _

private theorem integral_inequality_main_row_update_energy_increment (integrality_from_condition : ∀ m, Measurable (a m)) (unitary_inverse_product : ∀ m, Measurable (c m)) (hk : 3 ≤ N.card)
    {homogeneous_approximation lo hi : ℝ} (b_le_approximation : ∀ m μ, (a m μ : ℝ) ≤ homogeneous_approximation) (hca : ∀ m μ, c m μ ≤ a m μ)
    (sieve_nonzero_cond : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ homogeneous_approximation) (m : ℕ) :
    N.card * lo * integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m)) - homogeneous_approximation ^ 2 * Real.log p ≤
      lo * integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) (fun _ => c) m)) +
        inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N ((fun _ => a) - fun _ => c) m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min lo.toNNReal μ.toNNReal) := by
  have := additive_combinatorics_sieve.frobenius_energy_measure.is_finite_measure_frobenius_energy_measure (p := p)
  have from_membership : 1 ≤ N.card := by omega
  have h_ker_finrank_eq : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have h_approx_nonneg : 0 ≤ homogeneous_approximation := (NNReal.coe_nonneg _).trans (b_le_approximation 0 0)
  have hG : ∀ μ, (cone_defect_term N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * homogeneous_approximation := fun μ => by
    refine (sum_difference_upper_bound from_membership m μ).trans (mul_le_mul_of_nonneg_left ?_ h_ker_finrank_eq)
    rw [NNReal.coe_sub (hca m μ)]
    have := NNReal.coe_nonneg (c m μ)
    linarith [b_le_approximation m μ]
  have hS : ∀ μ, (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) (fun _ => c) m μ : ℝ) ≤ N.card * (2 * homogeneous_approximation) := fun μ => by
    unfold cone_lower_bound_cone_evaluation_decomposition_2
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
      rw [NNReal.coe_div]
      have h1 : ((∑ _v ∈ N, (a m μ + c m μ)) - cone_defect_term N ((fun _ => a) - fun _ => c) m μ : ℝ≥0) ≤
          ∑ _v ∈ N, (a m μ + c m μ) := tsub_le_self
      have h2 : ((∑ _v ∈ N, (a m μ + c m μ) : ℝ≥0) : ℝ) ≤ N.card * (2 * homogeneous_approximation) := by
        simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add]
        have := b_le_approximation m μ
        have : (c m μ : ℝ) ≤ a m μ := by exact_mod_cast hca m μ
        nlinarith
      have h3 : (((∑ _v ∈ N, (a m μ + c m μ)) - cone_defect_term N ((fun _ => a) - fun _ => c) m μ : ℝ≥0) : ℝ) ≤
          N.card * (2 * homogeneous_approximation) := (NNReal.coe_le_coe.2 h1).trans h2
      have h4 := NNReal.coe_nonneg ((∑ _v ∈ N, (a m μ + c m μ)) - cone_defect_term N ((fun _ => a) - fun _ => c) m μ)
      rw [NNReal.coe_ofNat]
      linarith
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, NNReal.coe_zero]; positivity
  have hM : ∀ μ : ℝ, ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) ≤ lo := fun μ => by
    have := NNReal.coe_le_coe.2 (min_le_left lo.toNNReal μ.toNNReal)
    rwa [Real.coe_toNNReal _ hlo.le] at this
  have h_mem_filter_3 : Measurable (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) (fun _ => c) m) :=
    (measurable_half_sum_minus_diff (N := N) integrality_from_condition unitary_inverse_product m).indicator measurable_set_construction_row_update_energy_increment
  have hmM : Measurable fun μ : ℝ => min lo.toNNReal μ.toNNReal := by fun_prop
  have i_two_ge_one := integrable_sign_function (p := p) (integrality_from_condition m) (b_le_approximation m)
  have alpha_plus_three_le_two_pow_i_two := integrable_sign_function (p := p) h_mem_filter_3 hS
  have index_type_d_lower_bound_one := product_integrability_row_update_energy_increment (p := p) (measurable_sum_difference (N := N) integrality_from_condition unitary_inverse_product m) hmM hG hM
  have hconst : ∫ _μ, homogeneous_approximation ^ 2 ∂inverse_measure_on_Ico p = homogeneous_approximation ^ 2 * Real.log p := by
    simp only [integral_const, smul_eq_mul, additive_combinatorics_sieve.frobenius_energy_measure.entropy_real_part]
    ring
  unfold integral_single inner_product_module_map_teichmuller
  calc N.card * lo * ∫ μ, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m) μ : ℝ) ∂inverse_measure_on_Ico p - homogeneous_approximation ^ 2 * Real.log p
      = ∫ μ, (N.card * lo * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m) μ : ℝ) - homogeneous_approximation ^ 2) ∂inverse_measure_on_Ico p := by
        rw [integral_sub (i_two_ge_one.const_mul _) (integrable_const _), integral_const_mul, hconst]
    _ ≤ ∫ μ, (lo * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) (fun _ => c) m) μ : ℝ) +
          (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
            additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ => min lo.toNNReal μ.toNNReal) μ) ∂inverse_measure_on_Ico p := by
        refine integral_mono ((i_two_ge_one.const_mul _).sub (integrable_const _)) ((alpha_plus_three_le_two_pow_i_two.const_mul _).add index_type_d_lower_bound_one) fun μ => ?_
        by_cases hμ : μ ∈ open_interval_one_to_p p
        · simp only [cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
          exact cardinality_inequality_row_update_energy_increment hk m μ (b_le_approximation m μ) (hca m μ) (sieve_nonzero_cond m μ) hlo hlh hhi
        · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, NNReal.coe_zero, mul_zero, add_zero]
          nlinarith [sq_nonneg homogeneous_approximation]
    _ = _ := by rw [integral_add (alpha_plus_three_le_two_pow_i_two.const_mul _) index_type_d_lower_bound_one, integral_const_mul]

private theorem sum_bound_by_log {f : ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) ≤ B * Real.log p := by
  have := additive_combinatorics_sieve.frobenius_energy_measure.is_finite_measure_frobenius_energy_measure (p := p)
  have hc : ∫ _μ, B ∂inverse_measure_on_Ico p = B * Real.log p := by
    simp only [integral_const, smul_eq_mul, additive_combinatorics_sieve.frobenius_energy_measure.entropy_real_part]
    ring
  unfold integral_single
  rw [← hc]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _)
    (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]; exact hf μ
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, hB]

theorem card_lo_sum_inequality {n : ℕ} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) {T homogeneous_approximation lo hi : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log p ≤ T) (b_le_approximation : ∀ m μ, (a m μ : ℝ) ≤ homogeneous_approximation)
    (hint : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (hk : 3 ≤ N.card)
    (sieve_nonzero_cond : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ homogeneous_approximation) :
    N.card * lo * top_val p n a - 10 * homogeneous_approximation ^ 2 * T ≤
      (lo.toNNReal : ℝ) * top_val p n (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) fun _ => c) +
        ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N ((fun _ => a) - fun _ => c) m))
          (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min lo.toNNReal μ.toNNReal) -
        3 * (lo.toNNReal : ℝ) * cone_error_sum p n N (fun _ => a) (fun _ => c) / (N.card - 2) := by
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have from_membership : 1 ≤ N.card := by omega
  have h_ker_finrank_eq : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have h_approx_nonneg : 0 ≤ homogeneous_approximation := (NNReal.coe_nonneg _).trans (b_le_approximation 0 0)
  have nonvanishing_log_representation : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [Real.coe_toNNReal _ hlo.le]
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.range n) =>
    integral_inequality_main_row_update_energy_increment (N := N) (p := p) ha.1 hc.1 hk b_le_approximation hca sieve_nonzero_cond hlo hlh hhi m
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have top_val_eq : top_val p n a = ∑ i ∈ Finset.range n, integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) := rfl
  have top_val_eq_2 : top_val p n (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) fun _ => c) =
      ∑ i ∈ Finset.range n, integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) (fun _ => c) i)) := rfl
  have complexification_tensor_lift : (n : ℝ) * (homogeneous_approximation ^ 2 * Real.log p) ≤ homogeneous_approximation ^ 2 * T := by nlinarith [sq_nonneg homogeneous_approximation]
  have h_vec_mul_zero : cone_error_sum p n N (fun _ => a) (fun _ => c) ≤ N.card * homogeneous_approximation * T := by
    unfold cone_error_sum
    calc ∑ m ∈ Finset.range n, integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N ((fun _ => a) - fun _ => c) m))
        ≤ ∑ _m ∈ Finset.range n, N.card * homogeneous_approximation * Real.log p := Finset.sum_le_sum fun m _ =>
          sum_bound_by_log (by positivity) fun μ => (sum_difference_upper_bound from_membership m μ).trans (by
            rw [NNReal.coe_sub (hca m μ)]
            have := NNReal.coe_nonneg (c m μ)
            nlinarith [b_le_approximation m μ])
      _ = N.card * homogeneous_approximation * (n * Real.log p) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ N.card * homogeneous_approximation * T := by gcongr
  have hL2 : 3 * lo * cone_error_sum p n N (fun _ => a) (fun _ => c) / (N.card - 2) ≤ 9 * homogeneous_approximation ^ 2 * T := by
    have transfer_prop_a : (0 : ℝ) < N.card - 2 := by linarith
    rw [div_le_iff₀ transfer_prop_a]
    have h1 : 3 * lo * cone_error_sum p n N (fun _ => a) (fun _ => c) ≤ 3 * lo * (N.card * homogeneous_approximation * T) := by
      gcongr
    have h2 : lo * N.card ≤ 3 * homogeneous_approximation * (N.card - 2) := by nlinarith
    have h_busemann_retraction_2 : 0 ≤ homogeneous_approximation * T := by positivity
    nlinarith
  have hC : ∑ x ∈ Finset.range n, lo * integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) (fun _ => c) x)) =
      lo * top_val p n (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) fun _ => c) := by rw [top_val_eq_2, Finset.mul_sum]
  rw [hC, ← top_val_eq] at hsum
  linarith

end additive_combinatorics_sieve.row_update_energy_increment
