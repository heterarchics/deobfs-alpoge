module
public import Proofs.cone_defect_estimates
public import Proofs.weight_defect_density
public import Proofs.cone_discrepancy_formula
public import Proofs.p_adic_grid_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_functional_analysis
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.Cone.cone_defect_term_and_discrepancy

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

theorem cone_set_measurable : MeasurableSet (support_interval p) := by
  unfold entropy_decomposition_determinant.module_map_teichmuller.support_interval
  exact measurableSet_Ioo

theorem nnreal_subtraction_lipschitz_cone_functional_analysis (x y x' y' : ℝ≥0) :
    |((x' - y' : ℝ≥0) : ℝ) - ((x - y : ℝ≥0) : ℝ)| ≤ |(x' : ℝ) - x| + |(y' : ℝ) - y| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [abs_le]
  constructor <;> linarith [le_abs_self ((x' : ℝ) - x), neg_abs_le ((x' : ℝ) - x), le_abs_self ((y' : ℝ) - y),
    neg_abs_le ((y' : ℝ) - y)]

theorem sq_diff_bound_by_product {x x' e s : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') (he : |x' - x| ≤ e) (hs : x' + x ≤ s) :
    |x' ^ 2 - x ^ 2| ≤ e * s := by
  rw [show x' ^ 2 - x ^ 2 = (x' - x) * (x' + x) by ring, abs_mul, abs_of_nonneg (add_nonneg hx' hx)]
  exact mul_le_mul he hs (add_nonneg hx' hx) ((abs_nonneg _).trans he)

theorem double_sum_bound_by_card_times_M {f : OnePoint (ZMod p) → ℝ} {C : ℝ} (h : ∀ v ∈ N, f v ≤ C) :
    ∑ v ∈ N, f v ≤ N.card * C := by
  simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

theorem cone_weight_continuity (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => limiting_density N ω := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun ω ω' => ?_).continuous
  rw [NNReal.dist_eq]
  refine (density_lipschitz N ω ω').trans ?_
  calc ∑ v ∈ N, |(ω v : ℝ) - ω' v| ≤ ∑ v ∈ N, dist ω ω' := Finset.sum_le_sum fun v _ => by
        rw [← NNReal.dist_eq]; exact dist_le_pi_dist ω ω' v
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem cone_aggregate_measurable {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ} (hd : ∀ v, Measurable (d v m)) :
    Measurable (cone_scaled_sum N d m) := by
  unfold cone_scaled_sum
  exact measurable_real_toNNReal.mul ((cone_weight_continuity N).measurable.comp
    (measurable_pi_iff.mpr fun v => (hd v).div measurable_real_toNNReal))

theorem cone_aggregate_sum_bound (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (cone_scaled_sum N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  unfold cone_scaled_sum
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [Real.toNNReal_of_nonpos hμ, zero_mul, NNReal.coe_zero]
    exact Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    have h := NNReal.coe_le_coe.mpr (density_upper_bound_probabilistic_independence_bounds N fun v => d v m μ / μ.toNNReal)
    simp only [NNReal.coe_sum, NNReal.coe_div, hμ'] at h
    rw [NNReal.coe_mul, hμ']
    refine (mul_le_mul_of_nonneg_left h hμ.le).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by field_simp

theorem cone_aggregate_lipschitz (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(cone_scaled_sum N d' m μ : ℝ) - cone_scaled_sum N d m μ| ≤ ∑ v ∈ N, |(d' v m μ : ℝ) - d v m μ| := by
  unfold cone_scaled_sum
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [Real.toNNReal_of_nonpos hμ, zero_mul, zero_mul, sub_self, abs_zero]
    exact Finset.sum_nonneg fun v _ => abs_nonneg _
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    rw [NNReal.coe_mul, NNReal.coe_mul, ← mul_sub, abs_mul, hμ', abs_of_pos hμ]
    refine (mul_le_mul_of_nonneg_left (density_lipschitz N _ _) hμ.le).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [NNReal.coe_div, hμ']
    rw [← sub_div, abs_div, abs_of_pos hμ]
    field_simp

theorem cone_mean_formula (m : ℕ) {μ : ℝ} (hμ : μ ∈ support_interval p) :
    (cone_upper_bound N a c m μ : ℝ) = ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) + cone_defect_term N (a - c) m μ) / 2 := by
  simp only [cone_upper_bound, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ]
  push_cast
  ring

theorem cone_max_formula (m : ℕ) {μ : ℝ} (hμ : μ ∈ support_interval p) :
    (cone_lower_bound_cone_evaluation_decomposition_2 N a c m μ : ℝ) = max ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) - cone_defect_term N (a - c) m μ) 0 / 2 := by
  simp only [cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_sub_def, NNReal.coe_sum,
    NNReal.coe_add]
  norm_num

theorem integrable_on_positive_ray {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ support_interval p, |f μ| ≤ C) :
    IntegrableOn f (support_interval p) (inverse_measure_on_Ico p) :=
  IntegrableOn.of_bound (measure_lt_top _ _) hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem cone_set_measurable fun μ hμ => by rw [Real.norm_eq_abs]; exact hC μ hμ)

theorem sum_beta_bounded_by_f (ha : ∀ v, decreasing_truncated_sequence_prop n (a v)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m μ, ∑ v ∈ N, (a v m μ : ℝ) ≤ B := by
  choose data_structure_bundle h_sq_eq using fun v => (ha v).2.1
  exact ⟨∑ v ∈ N, (data_structure_bundle v : ℝ), Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _,
    fun m μ => Finset.sum_le_sum fun v _ => NNReal.coe_le_coe.mpr (h_sq_eq v m μ)⟩

theorem difference_sum_le_original_sum (m : ℕ) (μ : ℝ) : ∑ v ∈ N, ((a - c) v m μ : ℝ) ≤ ∑ v ∈ N, (a v m μ : ℝ) :=
  Finset.sum_le_sum fun v _ => NNReal.coe_le_coe.mpr (by simp only [Pi.sub_apply]; exact tsub_le_self)

theorem integrable_on_squared_difference_cone_functional_analysis (ha : ∀ v, decreasing_truncated_sequence_prop n (a v)) (hc : ∀ v, decreasing_truncated_sequence_prop n (c v)) (m : ℕ) :
    IntegrableOn (fun μ => (cone_scaled_sum N (a - c) m μ : ℝ) ^ 2 - (cone_defect_term N (a - c) m μ : ℝ) ^ 2) (support_interval p) (inverse_measure_on_Ico p) := by
  obtain ⟨B, -, hB⟩ := sum_beta_bounded_by_f (N := N) ha
  have hd : ∀ v, Measurable ((a - c) v m) := fun v => ((ha v).1 m).sub ((hc v).1 m)
  refine integrable_on_positive_ray (((cone_aggregate_measurable hd).coe_nnreal_real.pow_const 2).sub
    ((measurable_sum_difference ha hc m).coe_nnreal_real.pow_const 2)) (B ^ 2) fun μ hμ => ?_
  have h0 := cone_element_positive hμ
  have hs := (cone_aggregate_sum_bound (N := N) (a - c) m μ).trans ((difference_sum_le_original_sum m μ).trans (hB m μ))
  have hi := (cone_discrepancy_le_sum (N := N) (a - c) m h0.le).trans ((difference_sum_le_original_sum m μ).trans (hB m μ))
  have hs0 := NNReal.coe_nonneg (cone_scaled_sum N (a - c) m μ)
  have kernel_preservation_bounded_height_polynomials_and_eigenform_existence := NNReal.coe_nonneg (cone_defect_term N (a - c) m μ)
  rw [abs_le]
  constructor <;> nlinarith

theorem sq_bound_by_k_delta {x k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : |x| ≤ k * (2 * δ)) :
    x ^ 2 ≤ 4 * k ^ 2 * δ := by
  have h0 := abs_nonneg x
  have hx := sq_abs x
  have h2 : |x| ^ 2 ≤ (k * (2 * δ)) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg k) hδ.le) (sub_nonneg.mpr hδ1)]

theorem bound_by_measure {X X' : ℕ → ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C) (h : ∀ m, ∀ μ ∈ support_interval p, ((X' m μ : ℝ) - X m μ) ^ 2 ≤ C) :
    defect_log p n X' X ≤ n * (C * (inverse_measure_on_Ico p).real Set.univ) := by
  unfold defect_log
  refine (Finset.sum_le_sum fun m _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  unfold l2_distance_squared
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hμ : μ ∈ support_interval p
  · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ]
    exact h m μ hμ
  · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ, hC]

theorem bilinear_form_integral_sq (f : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) = ∫ μ in support_interval p, (f μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p := by
  unfold inner_product_module_map_teichmuller additive_combinatorics_sieve.predicate_monotone_in_radius_v2
  rw [← integral_indicator cone_set_measurable]
  congr 1
  funext μ
  by_cases h : μ ∈ support_interval p
  · simp [Set.indicator_of_mem h, pow_two]
  · simp [Set.indicator_of_notMem h]

theorem cone_continuous_dependence (hW : prime_interval_and_condition_prop) (ha : ∀ v, decreasing_truncated_sequence_prop n (a v)) (hc : ∀ v, decreasing_truncated_sequence_prop n (c v))
    (hac : ∀ v i, ∀ μ ∈ support_interval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0, (∀ v, decreasing_truncated_sequence_prop n (a' v)) →
      (∀ v, decreasing_truncated_sequence_prop n (c' v)) → (∀ v i, ∀ μ ∈ support_interval p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) →
      (∀ v m, ∀ μ ∈ support_interval p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) →
      |cone_integral_difference p n N a' c' - cone_integral_difference p n N a c| ≤ K * δ ∧
        defect_log p n (cone_upper_bound N a' c') (cone_upper_bound N a c) ≤ K * δ ∧ defect_log p n (cone_lower_bound_cone_evaluation_decomposition_2 N a' c') (cone_lower_bound_cone_evaluation_decomposition_2 N a c) ≤ K * δ := by
  obtain ⟨cartan_matrix_condition, cartan_nonneg, hBs⟩ := sum_beta_bounded_by_f (N := N) ha
  have hk : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hMr : 0 ≤ ((inverse_measure_on_Ico p).restrict (support_interval p)).real Set.univ := measureReal_nonneg
  have hM : 0 ≤ (inverse_measure_on_Ico p).real Set.univ := measureReal_nonneg
  refine ⟨2 * n * N.card * (2 * cartan_matrix_condition + N.card) * ((inverse_measure_on_Ico p).restrict (support_interval p)).real Set.univ +
    4 * n * (N.card : ℝ) ^ 2 * (inverse_measure_on_Ico p).real Set.univ, ?_⟩
  intro δ hδ hδ1 a' c' ha' hc' _ box_extension_bound
  have hK1 : 0 ≤ 2 * n * N.card * (2 * cartan_matrix_condition + N.card) * ((inverse_measure_on_Ico p).restrict (support_interval p)).real Set.univ := by positivity
  have hK2 : 0 ≤ 4 * n * (N.card : ℝ) ^ 2 * (inverse_measure_on_Ico p).real Set.univ := by positivity
  have hsub : ∀ (f g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) v m μ, (f - g) v m μ = f v m μ - g v m μ :=
    fun _ _ _ _ _ => rfl
  have iterated_deriv_eq : ∀ m, ∀ μ ∈ support_interval p, ∑ v ∈ N, |((a' - c') v m μ : ℝ) - (a - c) v m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => double_sum_bound_by_card_times_M fun v _ => by
      obtain ⟨h1, h2⟩ := box_extension_bound v m μ hμ
      rw [hsub, hsub]
      refine (nnreal_subtraction_lipschitz_cone_functional_analysis _ _ _ _).trans ?_
      rw [abs_sub_comm] at h1 h2
      linarith
  have hSd : ∀ m, ∀ μ ∈ support_interval p, |∑ v ∈ N, ((a' v m μ : ℝ) + c' v m μ) - ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)| ≤
      N.card * (2 * δ) := fun m μ hμ => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (double_sum_bound_by_card_times_M fun v _ => ?_)
    obtain ⟨h1, h2⟩ := box_extension_bound v m μ hμ
    have h_coeff_eq_15 := abs_le.mp h1
    have h2' := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith [h_coeff_eq_15.1, h_coeff_eq_15.2, h2'.1, h2'.2]
  have h_log_height_bound_11 : ∀ m, ∀ μ ∈ support_interval p, |(cone_defect_term N (a' - c') m μ : ℝ) - cone_defect_term N (a - c) m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => (difference_bound_cone_defect_term_and_discrepancy _ _ m m μ).trans (iterated_deriv_eq m μ hμ)
  have cone_sum_diff_bound : ∀ m, ∀ μ ∈ support_interval p, |(cone_scaled_sum N (a' - c') m μ : ℝ) - cone_scaled_sum N (a - c) m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => (cone_aggregate_lipschitz _ _ m μ).trans (iterated_deriv_eq m μ hμ)
  have sum_bound_by_card : ∀ m, ∀ μ ∈ support_interval p, ∑ v ∈ N, ((a' - c') v m μ : ℝ) ≤ cartan_matrix_condition + N.card := fun m μ hμ => by
    refine (difference_sum_le_original_sum m μ).trans ?_
    have h : ∑ v ∈ N, (a' v m μ : ℝ) ≤ ∑ v ∈ N, ((a v m μ : ℝ) + 1) := Finset.sum_le_sum fun v _ => by
      have := abs_le.mp (box_extension_bound v m μ hμ).1
      linarith [this.1]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    linarith [hBs m μ]
  have hF : ∀ m, ∀ μ ∈ support_interval p, |((cone_scaled_sum N (a' - c') m μ : ℝ) ^ 2 - (cone_defect_term N (a' - c') m μ : ℝ) ^ 2) -
      ((cone_scaled_sum N (a - c) m μ : ℝ) ^ 2 - (cone_defect_term N (a - c) m μ : ℝ) ^ 2)| ≤
      2 * (N.card * (2 * δ) * (2 * cartan_matrix_condition + N.card)) := fun m μ hμ => by
    have h0 := (cone_element_positive hμ).le
    have d_le_b := (difference_sum_le_original_sum (a := a) (c := c) (N := N) m μ).trans (hBs m μ)
    have e1 := sq_diff_bound_by_product (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (cone_sum_diff_bound m μ hμ)
      (add_le_add ((cone_aggregate_sum_bound _ m μ).trans (sum_bound_by_card m μ hμ)) ((cone_aggregate_sum_bound _ m μ).trans d_le_b))
    have e2 := sq_diff_bound_by_product (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (h_log_height_bound_11 m μ hμ)
      (add_le_add ((cone_discrepancy_le_sum _ m h0).trans (sum_bound_by_card m μ hμ)) ((cone_discrepancy_le_sum _ m h0).trans d_le_b))
    have h_finrank_sum_eq := abs_le.mp e1
    have finrank_dual_sum := abs_le.mp e2
    rw [abs_le]
    constructor <;> nlinarith [h_finrank_sum_eq.1, h_finrank_sum_eq.2, finrank_dual_sum.1, finrank_dual_sum.2]
  refine ⟨?_, ?_, ?_⟩
  · unfold cone_integral_difference
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hm : ∀ m ∈ Finset.range n,
        |(∫ μ in support_interval p, ((cone_scaled_sum N (a' - c') m μ : ℝ) ^ 2 - (cone_defect_term N (a' - c') m μ : ℝ) ^ 2) ∂inverse_measure_on_Ico p) -
          ∫ μ in support_interval p, ((cone_scaled_sum N (a - c) m μ : ℝ) ^ 2 - (cone_defect_term N (a - c) m μ : ℝ) ^ 2) ∂inverse_measure_on_Ico p| ≤
        2 * (N.card * (2 * δ) * (2 * cartan_matrix_condition + N.card)) * ((inverse_measure_on_Ico p).restrict (support_interval p)).real Set.univ := fun m _ => by
      rw [← integral_sub (integrable_on_squared_difference_cone_functional_analysis ha' hc' m) (integrable_on_squared_difference_cone_functional_analysis ha hc m), ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (ae_restrict_of_forall_mem cone_set_measurable
        fun μ hμ => by rw [Real.norm_eq_abs]; exact hF m μ hμ)
    have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    nlinarith [mul_nonneg hK2 hδ.le]
  · refine (bound_by_measure (C := 4 * (N.card : ℝ) ^ 2 * δ) (by positivity) fun m μ hμ =>
      sq_bound_by_k_delta hk hδ hδ1 ?_).trans ?_
    · rw [cone_mean_formula m hμ, cone_mean_formula m hμ]
      have h1 := abs_le.mp (hSd m μ hμ)
      have h2 := abs_le.mp (h_log_height_bound_11 m μ hμ)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [mul_nonneg hK1 hδ.le]
  · refine (bound_by_measure (C := 4 * (N.card : ℝ) ^ 2 * δ) (by positivity) fun m μ hμ =>
      sq_bound_by_k_delta hk hδ hδ1 ?_).trans ?_
    · rw [cone_max_formula m hμ, cone_max_formula m hμ, ← sub_div, abs_div, abs_two, div_le_iff₀ two_pos]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have h1 := abs_le.mp (hSd m μ hμ)
      have h2 := abs_le.mp (h_log_height_bound_11 m μ hμ)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [mul_nonneg hK1 hδ.le]

theorem cone_energy_identity (hW : prime_interval_and_condition_prop) (ha : ∀ v, decreasing_truncated_sequence_prop n (a v)) (hc : ∀ v, decreasing_truncated_sequence_prop n (c v))
    (hac : ∀ v i, ∀ μ ∈ support_interval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    inner_product_of_Z_up p n (cone_upper_bound N a c) (cone_upper_bound N a c) + inner_product_of_Z_up p n (cone_lower_bound_cone_evaluation_decomposition_2 N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) + cone_integral_difference p n N a c =
      ∑ m ∈ Finset.range n, ∫ μ in support_interval p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (cone_scaled_sum N (a - c) m μ : ℝ) ^ 2) ∂inverse_measure_on_Ico p := by
  obtain ⟨data_structure_bundle, -, h_sq_eq⟩ := sum_beta_bounded_by_f (N := N) ha
  obtain ⟨transfer_data_structure_weight_decomposition_proximity, -, hBc⟩ := sum_beta_bounded_by_f (N := N) hc
  have hS : ∀ m μ, ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) ≤ data_structure_bundle + transfer_data_structure_weight_decomposition_proximity := fun m μ => by
    rw [Finset.sum_add_distrib]
    exact add_le_add (h_sq_eq m μ) (hBc m μ)
  have hG : ∀ m, ∀ μ ∈ support_interval p, (cone_defect_term N (a - c) m μ : ℝ) ≤ ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) := fun m μ hμ => by
    have := NNReal.coe_le_coe.mpr (cone_discrepancy_a_minus_c_bound (N := N) (a := a) (c := c) m (cone_element_positive hμ).le)
    simp only [NNReal.coe_sum, NNReal.coe_add] at this
    exact this
  have hC : ∀ m, ∀ μ ∈ support_interval p, (cone_lower_bound_cone_evaluation_decomposition_2 N a c m μ : ℝ) =
      ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) - cone_defect_term N (a - c) m μ) / 2 := fun m μ hμ => by
    rw [cone_max_formula m hμ, max_eq_left (sub_nonneg.mpr (hG m μ hμ))]
  have h_mem_filter_5 : ∀ m, Measurable fun μ => ∑ v ∈ N, (a v m μ + c v m μ) := fun m =>
    Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)
  have monomial_in_a : ∀ m, Measurable (cone_upper_bound N a c m) := fun m => by
    simp only [cone_upper_bound, additive_combinatorics_sieve.predicate_monotone_in_radius_v2]
    exact (((h_mem_filter_5 m).add (measurable_sum_difference ha hc m)).div_const 2).indicator cone_set_measurable
  have h_pos_expr : ∀ m, Measurable (cone_lower_bound_cone_evaluation_decomposition_2 N a c m) := fun m => by
    simp only [cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.predicate_monotone_in_radius_v2]
    exact (((h_mem_filter_5 m).sub (measurable_sum_difference ha hc m)).div_const 2).indicator cone_set_measurable
  have h_compat : ∀ m, IntegrableOn (fun μ => (cone_upper_bound N a c m μ : ℝ) ^ 2) (support_interval p) (inverse_measure_on_Ico p) := fun m =>
    integrable_on_positive_ray ((monomial_in_a m).coe_nnreal_real.pow_const 2) ((data_structure_bundle + transfer_data_structure_weight_decomposition_proximity) ^ 2) fun μ hμ => by
      rw [abs_of_nonneg (sq_nonneg _), cone_mean_formula m hμ]
      have := hS m μ
      have := hG m μ hμ
      have := NNReal.coe_nonneg (cone_defect_term N (a - c) m μ)
      nlinarith
  have upper_bound_complexity_degree_bounds : ∀ m, IntegrableOn (fun μ => (cone_lower_bound_cone_evaluation_decomposition_2 N a c m μ : ℝ) ^ 2) (support_interval p) (inverse_measure_on_Ico p) := fun m =>
    integrable_on_positive_ray ((h_pos_expr m).coe_nnreal_real.pow_const 2) ((data_structure_bundle + transfer_data_structure_weight_decomposition_proximity) ^ 2) fun μ hμ => by
      rw [abs_of_nonneg (sq_nonneg _), hC m μ hμ]
      have := hS m μ
      have := hG m μ hμ
      have := NNReal.coe_nonneg (cone_defect_term N (a - c) m μ)
      nlinarith
  simp only [inner_product_of_Z_up, cone_integral_difference, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hAC : IntegrableOn (fun μ => (cone_upper_bound N a c m μ : ℝ) ^ 2 + (cone_lower_bound_cone_evaluation_decomposition_2 N a c m μ : ℝ) ^ 2) (support_interval p) (inverse_measure_on_Ico p) :=
    (h_compat m).add (upper_bound_complexity_degree_bounds m)
  rw [bilinear_form_integral_sq, bilinear_form_integral_sq, ← integral_const_mul, ← integral_add (h_compat m) (upper_bound_complexity_degree_bounds m),
    ← integral_add hAC ((integrable_on_squared_difference_cone_functional_analysis ha hc m).const_mul _)]
  refine setIntegral_congr_fun cone_set_measurable fun μ hμ => ?_
  rw [cone_mean_formula m hμ, hC m μ hμ]
  ring

end additive_combinatorics_sieve.Cone.cone_functional_analysis
