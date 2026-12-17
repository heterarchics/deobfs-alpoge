module
public import Proofs.cone_integral_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_coefficient_and_variance_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ}

theorem closure_of_indicator (hUI : U ⊆ open_interval_one_to_p p) : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (combined_subspace U) = combined_subspace U := by
  funext μ
  by_cases hμ : μ ∈ U
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem (hUI hμ)]
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, combined_subspace, Set.indicator_apply, hμ]

theorem closure_scalar_mul (c : ℝ≥0) (γ : ℝ → ℝ≥0) : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c • γ) = c • additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p γ := by
  funext μ
  by_cases hμ : μ ∈ open_interval_one_to_p p <;> simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_apply, hμ]

theorem bilinear_form_scalar_mul_cone_coefficient_and_variance_identities (a b : ℝ≥0) (γ γ' : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p (a • γ) (b • γ') = a * b * inner_product_module_map_teichmuller p γ γ' := by
  unfold inner_product_module_map_teichmuller
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem bilinear_form_sum_scalar_family (hUI : U ⊆ open_interval_one_to_p p) (n : ℕ) {f g : ℕ → ℝ → ℝ≥0} (cf cg : ℕ → ℝ≥0) (hf : ∀ i, f i = cf i • combined_subspace U)
    (hg : ∀ i, g i = cg i • combined_subspace U) :
    cross_sum_p_adic p n f g = (∑ i ∈ Finset.range n, (cf i * cg i : ℝ)) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
  unfold cross_sum_p_adic
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf, hg, closure_scalar_mul, closure_scalar_mul, closure_of_indicator hUI, bilinear_form_scalar_mul_cone_coefficient_and_variance_identities]

theorem sum_split_constant_two_values (A B : ℝ) {m n : ℕ} (hm : m < n) :
    ∑ i ∈ Finset.range n, (if i < m then A else if i = m then B else 0) = m * A + B := by
  obtain ⟨t, rfl⟩ : ∃ t, n = m + 1 + t := ⟨n - m - 1, by omega⟩
  induction t with
  | zero =>
    rw [Nat.add_zero, Finset.sum_range_succ, if_neg (lt_irrefl m), if_pos rfl]
    have : ∑ i ∈ Finset.range m, (if i < m then A else if i = m then B else 0) = ∑ _i ∈ Finset.range m, A :=
      Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.1 hi)
    rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  | succ t ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, ih (by omega), if_neg (by omega), if_neg (by omega), add_zero]

theorem indicator_measurable_and_bounded (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) :
    Measurable (combined_subspace U) ∧ ∀ μ, combined_subspace U μ ≤ (p : ℝ≥0) := by
  refine ⟨measurable_real_toNNReal.indicator hU, fun μ => ?_⟩
  by_cases hμ : μ ∈ U
  · have h := (hUI hμ).2
    simp only [combined_subspace, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    push_cast
    linarith
  · simp [combined_subspace, hμ]

theorem summable_weighted_measure (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (cf : ℕ → ℝ≥0)
    (hf : ∀ i, f i = cf i • combined_subspace U) (hc1 : ∀ i, cf i ≤ 1) (h_frobenius_defect_eq : ∀ i, cf (i + 1) ≤ cf i)
    (hz : ∀ i, n ≤ i → cf i = 0) : decreasing_truncated_sequence_prop n f := by
  obtain ⟨hmeas, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := indicator_measurable_and_bounded hU hUI
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · rw [hf]; exact hmeas.const_smul _
  · rw [hf, Pi.smul_apply, smul_eq_mul]
    calc cf i * combined_subspace U μ ≤ 1 * p := mul_le_mul (hc1 i) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure μ) (by positivity) zero_le_one
      _ = p := one_mul _
  · rw [hf, hf, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h_frobenius_defect_eq i) (by positivity)
  · rw [hf, hz i hi, zero_smul]

theorem sum_split_product_two_values {m n : ℕ} (hm : m < n) (x₀ x₁ y₀ y₁ : ℝ≥0) :
    ∑ i ∈ Finset.range n, (((if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) : ℝ) *
      ((if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) : ℝ)) = m * ((x₀ : ℝ) * y₀) + (x₁ : ℝ) * y₁ := by
  rw [← sum_split_constant_two_values ((x₀ : ℝ) * y₀) ((x₁ : ℝ) * y₁) hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem coefficient_succ_formula (m : ℕ) (i : ℕ) :
    truncate_at_j (m + 1) (combined_subspace U) i = (if i < m then 1 else if i = m then 1 else 0 : ℝ≥0) • combined_subspace U := by
  unfold truncate_at_j
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h, Nat.lt_succ_of_lt h]
  · simp
  · simp [not_lt.2 h.le, h.ne', show ¬ i < m + 1 by omega]

theorem coefficient_base_formula (m : ℕ) (i : ℕ) :
    truncate_at_j m (combined_subspace U) i = (if i < m then 1 else if i = m then 0 else 0 : ℝ≥0) • combined_subspace U := by
  unfold truncate_at_j
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem epsilon_coefficient_upper_formula (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    cone_split_complement U m ε i = (if i < m then 1 else if i = m then 1 - ε else 0 : ℝ≥0) • combined_subspace U := by
  unfold cone_split_complement
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem epsilon_coefficient_lower_formula (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    cone_split_remainder U m ε i = (if i < m then 1 else if i = m then ε else 0 : ℝ≥0) • combined_subspace U := by
  unfold cone_split_remainder
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem single_coefficient_property (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {m n : ℕ} (hm : m < n) {f : ℕ → ℝ → ℝ≥0}
    (x₁ : ℝ≥0) (hx : x₁ ≤ 1) (hf : ∀ i, f i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • combined_subspace U) :
    decreasing_truncated_sequence_prop n f := by
  refine summable_weighted_measure hU hUI _ hf (fun i => ?_) (fun i => ?_) (fun i hi => ?_)
  · split_ifs <;> simp [hx]
  · rcases lt_trichotomy (i + 1) m with h | h | h
    · simp [h, show i < m by omega]
    · simp [h, show i < m by omega, hx]
    · simp [not_lt.2 h.le, h.ne']
  · simp [show ¬ i < m by omega, show i ≠ m by omega]

end additive_combinatorics_sieve.Cone.cone_coefficient_and_variance_identities
