module

public import Proofs.weighted_sum_complement
public import Proofs.finset_sum_cone_lemmas

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.cone_pairing_decomposition
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def truncated_weight_function_cone_pairing_decomposition (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then interval_indicator_probabilistic_independence_bounds_3 η l else 0
def complementary_weight_function (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, interval_indicator_probabilistic_independence_bounds_3 η l

theorem zero_is_valid_exponent : measurable_bdd_above_on_Ico p 0 := measurable_bdd_above_on_Ico.const 0
theorem one_is_unit_mod_p : measurable_bdd_above_on_Ico p 1 := measurable_bdd_above_on_Ico.const 1
theorem summable_preserves_property_p {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0}
    (h : ∀ i ∈ s, measurable_bdd_above_on_Ico p (γ i)) :
    measurable_bdd_above_on_Ico p (∑ i ∈ s, γ i) :=
  Finset.sum_induction _ (measurable_bdd_above_on_Ico p) (fun _ _ => measurable_bdd_above_on_Ico.add) zero_is_valid_exponent h
theorem low_preserves_property (l : ℝ) (j i : ℕ) : measurable_bdd_above_on_Ico p (truncated_weight_function_cone_pairing_decomposition η l j i) := by
  unfold truncated_weight_function_cone_pairing_decomposition
  split_ifs
  exacts [indicator_measure_property η l, zero_is_valid_exponent]
theorem indicator_satisfies_property_p : measurable_bdd_above_on_Ico p (complementary_weight_function η Λ) :=
  one_is_unit_mod_p.sub_2 (summable_preserves_property_p (p := p) fun l _ => indicator_measure_property η l).1
theorem kernel_idempotent (l μ : ℝ) : interval_indicator_probabilistic_independence_bounds_3 η l μ * interval_indicator_probabilistic_independence_bounds_3 η l μ = interval_indicator_probabilistic_independence_bounds_3 η l μ := by
  by_cases h : μ ∈ holds_for_small_eta η l <;> simp [interval_indicator_probabilistic_independence_bounds_3, h]
theorem kernel_indicator_orthogonal {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : interval_indicator_probabilistic_independence_bounds_3 η l μ * complementary_weight_function η Λ μ = 0 := by
  by_cases h : μ ∈ holds_for_small_eta η l
  · simpa [interval_indicator_probabilistic_independence_bounds_3, complementary_weight_function, h, tsub_eq_zero_iff_le] using
      Finset.single_le_sum (f := (interval_indicator_probabilistic_independence_bounds_3 η · μ)) (fun _ _ => zero_le) hl
  · simp [interval_indicator_probabilistic_independence_bounds_3, h]
section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_expand η l ≤ lo η l')
include hd
theorem kernel_support_separation {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ holds_for_small_eta η l)
    (hμ' : μ ∈ holds_for_small_eta η l') : l = l' :=
  le_antisymm (not_lt.1 fun e => lt_asymm (hμ'.2.trans_le (hd l' hl' l hl e)) hμ.1)
    (not_lt.1 fun e => lt_asymm (hμ.2.trans_le (hd l hl l' hl' e)) hμ'.1)
theorem distinct_kernels_orthogonal {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) :
    interval_indicator_probabilistic_independence_bounds_3 η l μ * interval_indicator_probabilistic_independence_bounds_3 η l' μ = 0 := by
  by_cases h : μ ∈ holds_for_small_eta η l
  · have h' : μ ∉ holds_for_small_eta η l' := fun h' => e (kernel_support_separation hd hl hl' h h')
    simp [interval_indicator_probabilistic_independence_bounds_3, h']
  · simp [interval_indicator_probabilistic_independence_bounds_3, h]
theorem kernel_indicator_partition : ∑ l ∈ Λ, interval_indicator_probabilistic_independence_bounds_3 η l + complementary_weight_function η Λ = 1 :=
  add_tsub_cancel_of_le fun μ => by
    by_cases hex : ∃ l ∈ Λ, μ ∈ holds_for_small_eta η l
    · obtain ⟨l, hl, hμ⟩ := hex
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
        simpa [interval_indicator_probabilistic_independence_bounds_3, hμ] using distinct_kernels_orthogonal hd hl hl' e.symm μ]
      simp [interval_indicator_probabilistic_independence_bounds_3, hμ]
    · rw [Finset.sum_apply, Finset.sum_eq_zero fun l hl => by
        simpa [interval_indicator_probabilistic_independence_bounds_3] using fun h => hex ⟨l, hl, h⟩]
      exact zero_le
end Disjoint

theorem multivariate_to_univariate {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → saturation_set → ZMod (p ^ n)}
    (hE : proper_analytic_action_data fun ω α => E α ω) : proper_analytic_action_data fun ω (q : σ × Fin n) => distribution_concentration_property p q.2 (E q.1 ω) :=
  hE.comp (equiv_is_measurable (((Equiv.refl σ).arrowCongr (.ofBijective _ (digit_bijective n))).trans
    (Equiv.curry _ _ _).symm))
variable (D) in
def polynomial_span_set (E : saturation_set → ZMod (p ^ n)) : Set W.M.F :=
  {y | ∃ γ, (∀ i, measurable_bdd_above_on_Ico p (γ i)) ∧ y = digit_weighted_sum D n γ E}

theorem constant_coefficient_identity : complement_weight_element D n η Λ = digit_weighted_sum D n fun _ => complementary_weight_function η Λ := rfl
theorem product_distribution_equal_weights {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : saturation_set → ZMod (p ^ n)) :
    digit_weighted_sum D n γ E = digit_weighted_sum D n γ' E :=
  finite_sum_congruence_scaled_grid_lattice_3 fun i hi => by rw [h i (Finset.mem_range.1 hi)]
variable [W.IsDense] {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E)
include hE
theorem evaluation_smul_cone_pairing_decomposition {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (c : ℝ≥0) :
    digit_weighted_sum D n (c • γ) E = c • digit_weighted_sum D n γ E :=
  (weight_family_linearity h h c hE).2.1
theorem product_distribution_zero_weight : digit_weighted_sum D n 0 E = 0 := by
  simpa [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] using evaluation_smul_cone_pairing_decomposition (D := D) hE (fun _ => zero_is_valid_exponent) 0
theorem span_is_submodule : convex_hull_like_set (polynomial_span_set D E) := by
  obtain ⟨𝒦, cone_indep_bounds, mem, -⟩ :=
    D.flat (E := fun i : Fin n => distribution_concentration_property p i ∘ E)
      (hE.comp (equiv_is_measurable (.ofBijective _ (digit_bijective n))))
  refine cone_indep_bounds.subset_cone_is_cone ⟨⟨0, fun _ => zero_is_valid_exponent, (product_distribution_zero_weight hE).symm⟩, ?_, ?_⟩ ?_
  · rintro a _ ⟨γ, hγ, rfl⟩
    exact ⟨a • γ, fun i => (hγ i).smul a, (evaluation_smul_cone_pairing_decomposition hE hγ a).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (weight_family_linearity hγ hγ' 0 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact cone_indep_bounds.finsum_mem_cone fun i hi => mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
theorem evaluation_finite_sum_cone_pairing_decomposition {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, measurable_bdd_above_on_Ico p (γ q i)) :
    span_of_finset_pairwise s (fun q => digit_weighted_sum D n (γ q) E) = digit_weighted_sum D n (∑ q ∈ s, γ q) E := by
  classical
  have hf := span_is_submodule (D := D) hE
  induction s using Finset.induction_on with
  | empty => simpa using (product_distribution_zero_weight (D := D) hE).symm
  | insert a s ha ih =>
    have hs : ∀ i, measurable_bdd_above_on_Ico p ((∑ q ∈ s, γ q) i) := fun i => by
      rw [Finset.sum_apply]; exact summable_preserves_property_p fun q _ => h q i
    rw [weighted_avg_insert_decompose hf ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha]
    exact ((weight_family_linearity (h a) hs 0 hE).1).symm
theorem inner_product_truncated_pair {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) :
    fin_sum_inclusion (digit_weighted_sum D n (truncated_weight_function_cone_pairing_decomposition η l j) E) (digit_weighted_sum D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((interval_indicator_probabilistic_independence_bounds_3 η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(weight_family_linearity (D := D) (fun i => low_preserves_property l j i) hγ 0 hE).2.2,
    ← Finset.sum_subset (Finset.range_mono hj)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [truncated_weight_function_cone_pairing_decomposition, Finset.mem_range.1 hi]
  · intro i _ hi
    simp [truncated_weight_function_cone_pairing_decomposition, Finset.mem_range.not.1 hi]
omit hE in
theorem integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv {l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) : ∫ μ, (interval_indicator_probabilistic_independence_bounds_3 η l μ : ℝ) ∂D.m = log_ratio_expr η := by
  rw [D.dense_system_measure_is_canonical (le_trans (by norm_num) h.prime_bound_3)]
  exact h.integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv.1
theorem inner_product_truncated_with_top {l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {j : ℕ} (hj : j ≤ n) :
    fin_sum_inclusion (digit_weighted_sum D n (truncated_weight_function_cone_pairing_decomposition η l j) E) (gamma_condition W E) = j * log_ratio_expr η := by
  rw [← unit_weight_recovers_W (D := D) hE, inner_product_truncated_pair (D := D) hE hj fun _ => one_is_unit_mod_p]
  simp [integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv h]
theorem inner_product_between_weighted_elements_at_levels_j_jprime {l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    fin_sum_inclusion (digit_weighted_sum D n (truncated_weight_function_cone_pairing_decomposition η l j) E) (digit_weighted_sum D n (truncated_weight_function_cone_pairing_decomposition η l j') E) = j * log_ratio_expr η := by
  rw [inner_product_truncated_pair (D := D) hE (hj.trans hj') fun i => low_preserves_property l j' i,
    Finset.sum_eq_card_nsmul (b := log_ratio_expr η) fun i hi => ?_]
  · simp
  simp only [truncated_weight_function_cone_pairing_decomposition, if_pos ((Finset.mem_range.1 hi).trans_le hj), kernel_idempotent, integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv h]
theorem inner_product_with_total_is_zero {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    fin_sum_inclusion (digit_weighted_sum D n (truncated_weight_function_cone_pairing_decomposition η l j) E) (complement_weight_element D n η Λ E) = 0 := by
  rw [constant_coefficient_identity, inner_product_truncated_pair (D := D) hE hj fun _ => indicator_satisfies_property_p]
  simp [kernel_indicator_orthogonal hl]
theorem cross_level_inner_product_zero (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_expand η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ)
    (hl' : l' ∈ Λ) (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    fin_sum_inclusion (digit_weighted_sum D n (truncated_weight_function_cone_pairing_decomposition η l j) E) (digit_weighted_sum D n (truncated_weight_function_cone_pairing_decomposition η l' j') E) = 0 := by
  rw [inner_product_truncated_pair (D := D) hE hj fun i => low_preserves_property l' j' i]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold truncated_weight_function_cone_pairing_decomposition
  split_ifs <;> simp [distinct_kernels_orthogonal hd hl hl' e]
theorem sup_of_levels_equals_total (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_expand η l ≤ lo η l') :
    span_of_finset_pairwise Finset.univ (fun l : Λ => digit_weighted_sum D n (truncated_weight_function_cone_pairing_decomposition η l n) E) ⊞₂ complement_weight_element D n η Λ E = gamma_condition W E := by
  rw [evaluation_finite_sum_cone_pairing_decomposition (D := D) hE _ fun q : Λ => low_preserves_property (η := η) q n, constant_coefficient_identity,
    ← (weight_family_linearity (D := D) ?_ (fun _ => indicator_satisfies_property_p) 0 hE).1, ← unit_weight_recovers_W (D := D) hE]
  · refine product_distribution_equal_weights (fun i hi => ?_) E
    simp only [Pi.add_apply, Finset.sum_apply, truncated_weight_function_cone_pairing_decomposition, if_pos hi, Finset.sum_coe_sort Λ (interval_indicator_probabilistic_independence_bounds_3 η)]
    exact kernel_indicator_partition hd
  · exact fun i => by rw [Finset.sum_apply]; exact summable_preserves_property_p fun q _ => low_preserves_property _ _ _
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.cone_pairing_decomposition
