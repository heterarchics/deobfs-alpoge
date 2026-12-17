module
public import Proofs.weighted_sum_construction_3
public import Proofs.sieve_equidistribution_estimate
public import Proofs.cone_construction_equidistribution
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.three_branch_norm_identity
public import Proofs.cone_volume_truncation
public import Proofs.binomial_triangular_matrix
public import Proofs.cone_decomposition_validity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.measurable_weight_properties
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

open Classical in
theorem measurable_function_property_preserved {r m k n : ℕ} {d : ℝ → ℕ} (hdm : Measurable d) (hdn : ∀ μ, d μ ≤ n) (i : Fin (m + 1)) :
    decreasing_truncated_sequence_prop n (truncation_cone_approximation.shifted_threshold_coefficient r m k d i) := by
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold truncation_cone_approximation.shifted_threshold_coefficient
    exact (measurable_from_nat (f := fun e : ℕ => if (i : ℕ) + j < e then
      ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hdm
  · unfold truncation_cone_approximation.shifted_threshold_coefficient
    split_ifs
    · exact_mod_cast (by omega : 5 * r - k + (m - (i : ℕ) - j) ≤ 5 * r + m)
    · exact zero_le'
  · unfold truncation_cone_approximation.shifted_threshold_coefficient
    split_ifs with h1 h2
    · exact_mod_cast (by omega : 5 * r - k + (m - (i : ℕ) - (j + 1)) ≤ 5 * r - k + (m - (i : ℕ) - j))
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · funext μ
    unfold truncation_cone_approximation.shifted_threshold_coefficient
    rw [if_neg (by have := hdn μ; omega)]
    rfl

theorem of_truncation_cone_approximation {r m k n : ℕ} {d : ℝ → ℕ} (hdm : Measurable d) (hdn : ∀ μ, d μ ≤ n) :
    all_satisfy_predicate n (truncation_cone_approximation.shifted_threshold_coefficient r m k d) := fun i => measurable_function_property_preserved hdm hdn i

theorem scaling_preserves_property_measurable_weight_properties {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (c : ℝ≥0) :
    decreasing_truncated_sequence_prop n (fun j μ => a j μ / c) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  refine ⟨fun j => ?_, ⟨B / c, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [div_eq_mul_inv]
    exact (h1 j).mul_const _
  · simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hB j μ) zero_le'
  · simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (h3 j μ) zero_le'
  · funext μ
    simp [h4 j hj]

theorem composed_construction_satisfies_property {r n : ℕ} (k : ℕ) (g : Parameters) {f : ℕ → ℕ} (bilinear_form_neg_left : ∀ i, f i ≤ n) :
    all_satisfy_predicate n (truncation_cone_approximation.index_shift_operator r k (truncation_cone_approximation.shifted_threshold_coefficient r (r - k) k (weighted_sum_over_partition g f))) :=
  truncation_cone_approximation.truncation_preserves_property_truncation_cone_approximation (of_truncation_cone_approximation (cone_construction_equidistribution.measurable_cone_construction_equidistribution g f) (cone_construction_equidistribution.measure_bounded_by_n g bilinear_form_neg_left))

def normalized_composed_construction (r k : ℕ) (g : Parameters) (f : ℕ → ℕ) : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  fun α j μ => truncation_cone_approximation.index_shift_operator r k (truncation_cone_approximation.shifted_threshold_coefficient r (r - k) k (weighted_sum_over_partition g f)) α.2 j μ / (10 * r : ℝ≥0)

theorem normalized_construction_satisfies_property {r n : ℕ} (k : ℕ) (g : Parameters) {f : ℕ → ℕ} (bilinear_form_neg_left : ∀ i, f i ≤ n) (α : Unit × Fin (r + 1)) :
    decreasing_truncated_sequence_prop n (normalized_composed_construction r k g f α) := by
  exact scaling_preserves_property_measurable_weight_properties (composed_construction_satisfies_property k g bilinear_form_neg_left α.2) (10 * r : ℝ≥0)

theorem le_one_measurable_weight_properties {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) (g : Parameters) (f : ℕ → ℕ) (α : Unit × Fin (r + 1)) (j : ℕ)
    (μ : ℝ) : normalized_composed_construction r k g f α j μ ≤ 1 := by
  have eval_sum_result : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  have h_degree_bound_13 : ∀ i j μ, truncation_cone_approximation.shifted_threshold_coefficient r (r - k) k (weighted_sum_over_partition g f) i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
    intro i j μ
    unfold truncation_cone_approximation.shifted_threshold_coefficient
    split_ifs
    · exact_mod_cast (by omega : 5 * r - k + (r - k - (i : ℕ) - j) ≤ 6 * r)
    · exact zero_le'
  have intertwining_structured_decomposition_partition_3 : truncation_cone_approximation.index_shift_operator r k (truncation_cone_approximation.shifted_threshold_coefficient r (r - k) k (weighted_sum_over_partition g f)) α.2 j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
    unfold truncation_cone_approximation.index_shift_operator
    split_ifs
    · exact h_degree_bound_13 _ _ _
    · exact zero_le'
  unfold normalized_composed_construction
  rw [div_le_one eval_sum_result]
  exact intertwining_structured_decomposition_partition_3.trans (by exact_mod_cast (by omega : 6 * r ≤ 10 * r))

theorem satisfies_property_measurable_weight_properties (r k : ℕ) (g : Parameters) (f : ℕ → ℕ) (α : Unit × Fin (r + 1)) : g.consistent_weighting (normalized_composed_construction r k g f α) := by
  constructor
  · intro m i hi μ hμ μ' hμ'
    unfold normalized_composed_construction truncation_cone_approximation.index_shift_operator truncation_cone_approximation.shifted_threshold_coefficient
    rw [spectral_character_approximation.three_branch_norm_bounds.selector_at_matching_index g f hi hμ, spectral_character_approximation.three_branch_norm_bounds.selector_at_matching_index g f hi hμ']
  · intro m μ hμ
    unfold normalized_composed_construction truncation_cone_approximation.index_shift_operator truncation_cone_approximation.shifted_threshold_coefficient
    rw [spectral_character_approximation.three_branch_norm_bounds.selector_outside_partition g f hμ]
    simp

theorem scaled_sum_equals_counting_function {r k n : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) (g : Parameters) {f : ℕ → ℕ} (bilinear_form_neg_left : ∀ i, f i ≤ n)
    (P : Nat.Primes) {E : product_finite_type → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) :
    (10 * r : ℝ≥0) • sieve_equidistribution.conditional_main_term (w := w) P n (fun φ l => normalized_composed_construction r k g f (φ, l)) E (some 0) =
      build_cone_element_from_a (w := w) n (truncation_cone_approximation.index_shift_operator r k (truncation_cone_approximation.shifted_threshold_coefficient r (r - k) k (weighted_sum_over_partition g f))) P E := by
  have eval_sum_result : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  unfold sieve_equidistribution.conditional_main_term build_cone_element_from_a
  split_ifs with h7
  · have height_product_bound_height_invariance_and_dependence : ∀ u : Unit → (w.core P).W'.M.F, span_of_finset_pairwise Finset.univ u = u () := by
      intro u
      unfold span_of_finset_pairwise
      rw [Finset.univ_unique, Finset.toList_singleton]
      simp [normed_smul_metric_space.op_zero_right]
    rw [height_product_bound_height_invariance_and_dependence]
    show (10 * r : ℝ≥0) • cone_with_integer_shift (w.sys P h7) n (fun l : Fin (r + 1) => normalized_composed_construction r k g f ((), l))
      (fun o l => E o ((), l)) 0 = _
    unfold cone_with_integer_shift
    have pair_shift_succ : (fun ω => binomial_power_matrix (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (r + 1) => E ω ((), l))) =
        fun ω l => E ω ((), l) := by
      funext ω
      rw [Int.cast_zero]
      unfold binomial_power_matrix
      rw [spectral_character_approximation.cone_evaluation_bounds.at_zero_is_one, Matrix.one_mulVec]
    rw [pair_shift_succ]
    let e : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun z l => z ((), l), invFun := fun z x => z x.2,
        left_inv := fun z => funext fun x => by cases x; rfl, right_inv := fun z => rfl }
    have hF : uniform_random_variable fun ω l => E ω ((), l) := independent_family_measure.indep_equiv_map hE e
    rw [← additive_combinatorics_sieve.Cone.smul_rational_approximation_construction (S := w.sys P h7) (hA := fun l => normalized_construction_satisfies_property k g bilinear_form_neg_left ((), l))
      (t := (10 * r : ℝ≥0)) (hF := hF)]
    congr 1
    funext l j μ
    show (10 * r : ℝ≥0) * normalized_composed_construction r k g f ((), l) j μ = _
    unfold normalized_composed_construction
    exact mul_div_cancel₀ _ eval_sum_result
  · simp

theorem is_equivalence_x {r k n : ℕ} (g : Parameters) {f : ℕ → ℕ} (bilinear_form_neg_left : ∀ i, f i ≤ n) (P : Nat.Primes) :
    Eqv (build_cone_element_from_a (w := w) n (truncation_cone_approximation.index_shift_operator r k (truncation_cone_approximation.shifted_threshold_coefficient r (r - k) k (weighted_sum_over_partition g f))) P) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [build_cone_element_from_a, dif_pos h]
    exact (additive_combinatorics_sieve.Cone.transform_preserves_validity (w.sys P h) (composed_construction_satisfies_property k g bilinear_form_neg_left)).eqv γ _ (cone_construction_equidistribution.equidistribution_preserved_under_inclusion hE)
  · simp only [build_cone_element_from_a, dif_neg h]
    first
    | exact smul_zero_eq_zero_indexed_family_kernel_3 γ
    | simp

theorem satisfies_measurable_weight_properties (g : Parameters) {f : ℕ → ℕ} {n : ℕ} (bilinear_form_neg_left : ∀ i, f i ≤ n) : decreasing_truncated_sequence_prop n (weighted_indicator_sum_sieve_approximation_2 g f) := by
  exact spectral_character_approximation.three_branch_norm_bounds.step_function_bounded_three_branch_norm_bounds g f bilinear_form_neg_left

theorem reindexed_value_bounded_by_one (g : Parameters) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : weighted_indicator_sum_sieve_approximation_2 g f j μ ≤ 1 := by
  rw [spectral_character_approximation.three_branch_norm_bounds.step_function_eq_selector_apply]
  unfold truncation_cone_approximation.of_submodule
  split_ifs <;> simp

end spectral_character_approximation.normalization_structure.measurable_weight_properties
