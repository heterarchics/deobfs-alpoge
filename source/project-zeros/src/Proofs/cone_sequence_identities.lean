module

public import Proofs.valuation_truncation_identities

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.cone_sequence_polynomial_identities

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.coprime_polynomial_existence spectral_character_approximation.Filter spectral_character_approximation.Filter.admissible_data_probabilistic_independence_bounds

private theorem explicit_formula_cone_sequence_polynomial_identities {r : ℕ} (f : ℝ → ℝ≥0) (i : Fin (r + 1)) (m : ℕ) (μ : ℝ) :
    decreasing_scalar_cone_sequence r r f i m μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (if m < r then f μ else 0) := by
  simp only [decreasing_scalar_cone_sequence, additive_combinatorics_sieve.Cone.truncate_at_j, Pi.smul_apply, nsmul_eq_mul]
  split_ifs <;> simp

private theorem satisfies_cone_sequence_polynomial_identities_2 {r n : ℕ} (hrn : r ≤ n) {f : ℝ → ℝ≥0} (hf : Measurable f) (a : ℝ≥0)
    (bilinear_form_add_left_pointwise_product_bilinear_shift : ∀ μ, f μ ≤ a) : all_satisfy_predicate n (decreasing_scalar_cone_sequence r r f) := by
  intro i
  refine ⟨fun m => ?_, ⟨r * a, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · rw [show decreasing_scalar_cone_sequence r r f i m = fun μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * (if m < r then f μ else 0) from
      funext (explicit_formula_cone_sequence_polynomial_identities f i m)]
    by_cases h : m < r
    · simp only [h, ↓reduceIte]
      exact measurable_const.mul hf
    · simp only [h, ↓reduceIte]
      exact measurable_const
  · rw [explicit_formula_cone_sequence_polynomial_identities]
    refine mul_le_mul' (by exact_mod_cast Nat.sub_le r i) ?_
    split_ifs
    · exact bilinear_form_add_left_pointwise_product_bilinear_shift μ
    · exact zero_le
  · rw [explicit_formula_cone_sequence_polynomial_identities, explicit_formula_cone_sequence_polynomial_identities]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · funext μ
    rw [explicit_formula_cone_sequence_polynomial_identities]
    have h : ¬ m < r := by omega
    simp [h]

private theorem satisfies_cone_sequence_polynomial_identities_3 (p : ℕ) {r : ℕ} (f : ℝ → ℝ≥0) : modulus_growth_condition_sieve_constructions p (decreasing_scalar_cone_sequence r r f) := by
  intro i j μ _
  rw [explicit_formula_cone_sequence_polynomial_identities, explicit_formula_cone_sequence_polynomial_identities]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  exact_mod_cast (by simp only [Fin.val_succ, Fin.coe_castSucc]; omega :
    r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ))

theorem indicator_properties_cone_sequence_polynomial_identities {p : ℕ} [Fact p.Prime] {r n : ℕ} (hrn : r ≤ n) {𝒥 : Set ℝ} (jacket_instance : MeasurableSet 𝒥)
    (a : ℝ≥0) (k : ℕ) :
    all_satisfy_predicate n (decreasing_scalar_cone_sequence r r (indicator_min_truncation a k 𝒥)) ∧ modulus_growth_condition_sieve_constructions p (decreasing_scalar_cone_sequence r r (indicator_min_truncation a k 𝒥)) ∧
      all_satisfy_predicate n (decreasing_scalar_cone_sequence r r (indicator_complement_truncation a k 𝒥)) ∧ modulus_growth_condition_sieve_constructions p (decreasing_scalar_cone_sequence r r (indicator_complement_truncation a k 𝒥)) ∧
      approximate_nondecreasing p (fun μ => ((k : ℝ) * μ).toNNReal) (decreasing_scalar_cone_sequence r r (indicator_min_truncation a k 𝒥)) ∧
      (k = 0 → decreasing_scalar_cone_sequence r r (indicator_min_truncation a k 𝒥) = 0) ∧
      decreasing_scalar_cone_sequence r r (indicator_min_truncation a k 𝒥) + decreasing_scalar_cone_sequence r r (indicator_complement_truncation a k 𝒥) = a • decreasing_scalar_cone_sequence r r (𝒥.indicator fun _ => (1 : ℝ≥0)) ∧
      Measurable (indicator_min_truncation a k 𝒥) ∧ Measurable (indicator_complement_truncation a k 𝒥) := by
  classical
  have preservation : Measurable (indicator_min_truncation a k 𝒥) :=
    (measurable_const.min (measurable_const.mul measurable_id).real_toNNReal).indicator jacket_instance
  have hrm : Measurable (indicator_complement_truncation a k 𝒥) :=
    (measurable_const.sub (measurable_const.mul measurable_id).real_toNNReal).indicator jacket_instance
  have hca : ∀ μ, indicator_min_truncation a k 𝒥 μ ≤ a := by
    intro μ
    rw [indicator_min_truncation, Set.indicator_apply]
    split_ifs
    · exact min_le_left _ _
    · exact zero_le
  have h_pair_elim : ∀ μ, indicator_min_truncation a k 𝒥 μ ≤ ((k : ℝ) * μ).toNNReal := by
    intro μ
    rw [indicator_min_truncation, Set.indicator_apply]
    split_ifs
    · exact min_le_right _ _
    · exact zero_le
  have hra : ∀ μ, indicator_complement_truncation a k 𝒥 μ ≤ a := by
    intro μ
    rw [indicator_complement_truncation, Set.indicator_apply]
    split_ifs
    · exact tsub_le_self
    · exact zero_le
  refine ⟨satisfies_cone_sequence_polynomial_identities_2 hrn preservation a hca, satisfies_cone_sequence_polynomial_identities_3 p _, satisfies_cone_sequence_polynomial_identities_2 hrn hrm a hra, satisfies_cone_sequence_polynomial_identities_3 p _, ?_, ?_, ?_,
    preservation, hrm⟩
  · intro i j μ _
    rw [explicit_formula_cone_sequence_polynomial_identities, explicit_formula_cone_sequence_polynomial_identities]
    have hi : r - ((i.castSucc : Fin (r + 1)) : ℕ) = r - ((i.succ : Fin (r + 1)) : ℕ) + 1 := by
      have := i.isLt
      simp only [Fin.val_succ, Fin.coe_castSucc]
      omega
    rw [hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine add_le_add le_rfl ?_
    split_ifs
    · exact h_pair_elim μ
    · exact zero_le
  · rintro rfl
    funext i j μ
    rw [explicit_formula_cone_sequence_polynomial_identities]
    simp [indicator_min_truncation, min_eq_right (zero_le : (0 : ℝ≥0) ≤ a)]
  · funext i j μ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [explicit_formula_cone_sequence_polynomial_identities, explicit_formula_cone_sequence_polynomial_identities, explicit_formula_cone_sequence_polynomial_identities]
    have key : indicator_min_truncation a k 𝒥 μ + indicator_complement_truncation a k 𝒥 μ = a * 𝒥.indicator (fun _ => (1 : ℝ≥0)) μ := by
      by_cases h : μ ∈ 𝒥
      · simp only [indicator_min_truncation, indicator_complement_truncation, Set.indicator_of_mem h, mul_one]
        rw [add_comm]
        exact tsub_add_min
      · simp [indicator_min_truncation, indicator_complement_truncation, h]
    split_ifs
    · rw [← mul_add, key]
      ring
    · simp

end spectral_character_approximation.Filter.cone_sequence_polynomial_identities
