module

public import Proofs.gauss_sum_moment_function
public import Proofs.probabilistic_independence_bounds_5
import Proofs.cone_approximation_bounds_3
import Proofs.cone_decomposition_validity
import Proofs.cone_construction_properties
public import Proofs.weight_fn_pairing
public import Proofs.cone_scalar_mul_evaluation
public import Proofs.double_sum_operator_norm
public import Proofs.index_shift_step_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.truncation_cone_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

theorem sup_preserves {n : ℕ} (s : Finset ℕ) (g : ℕ → ℕ → ℝ → ℝ≥0) (hg : ∀ k ∈ s, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (g k)) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (fun j μ => s.sup fun k => g k j μ) := by
  classical
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · have e : (fun μ => s.sup fun k => g k j μ) = s.sup (fun k => g k j) := by
      funext μ
      exact (Finset.sup_apply s (fun k => g k j) μ).symm
    show Measurable (fun μ => s.sup fun k => g k j μ)
    rw [e]
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simp only [Finset.sup_empty]
      exact measurable_const
    · rw [← Finset.sup'_eq_sup hs]
      exact Finset.measurable_sup' hs fun k hk => (hg k hk).1 j
  · let B : ℕ → ℝ≥0 := fun k => if h : k ∈ s then (hg k h).2.1.choose else 0
    refine ⟨s.sup B, fun j μ => Finset.sup_le fun k hk => ?_⟩
    have hB : g k j μ ≤ B k := by
      simp only [B, dif_pos hk]
      exact (hg k hk).2.1.choose_spec j μ
    exact hB.trans (Finset.le_sup hk)
  · exact Finset.sup_mono_fun fun k hk => (hg k hk).2.2.1 j μ
  · show (fun μ => s.sup fun k => g k j μ) = 0
    funext μ
    refine le_antisymm (Finset.sup_le fun k hk => ?_) zero_le
    rw [(hg k hk).2.2.2 j hj]

theorem of_truncation_cone_approximation (hf : bounded_support_function p n ϖ f) : all_satisfy_predicate n (shifted_threshold_coefficient r m k f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if (i : ℕ) + j < t then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · unfold shifted_threshold_coefficient
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold shifted_threshold_coefficient
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold shifted_threshold_coefficient
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem of_derived : nondecreasing_with_shifted_j p (shifted_threshold_coefficient r m k f) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · unfold shifted_threshold_coefficient
    simp only [Fin.val_succ, Fin.coe_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · unfold shifted_threshold_coefficient
    simp only [Fin.val_succ, Fin.coe_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact le_rfl

theorem truncation_preserves_property_truncation_cone_approximation {a : mono_data m} (ha : all_satisfy_predicate n a) : all_satisfy_predicate n (index_shift_operator r k a) := by
  intro i
  by_cases h : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m
  · have e : index_shift_operator r k a i = a ⟨(i : ℕ) - k, by omega⟩ := by
      funext j μ
      simp only [index_shift_operator, dif_pos h]
    rw [e]
    exact ha _
  · have e : index_shift_operator r k a i = fun _ _ => 0 := by
      funext j μ
      simp only [index_shift_operator, dif_neg h]
    rw [e]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem truncated_function_has_property (hf : bounded_support_function p n ϖ f) : all_satisfy_predicate n (sup_over_shifted_coefficients r k f) := by
  intro i
  exact sup_preserves (Finset.range (k + 1)) (fun k' => index_shift_operator r k' (shifted_threshold_coefficient r (r - k') k' f) i)
    fun k' _ => truncation_preserves_property_truncation_cone_approximation (of_truncation_cone_approximation hf) i

theorem base_truncation_has_property (hf : bounded_support_function p n ϖ f) : all_satisfy_predicate n (taylor_coefficient_matrix r f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((6 * r : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if j < t then ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - t) : ℕ) : ℝ≥0) else 0)).comp
        hf.measurable
  · unfold taylor_coefficient_matrix
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold taylor_coefficient_matrix
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold taylor_coefficient_matrix
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem cone_volume_upper_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : bounded_support_function p n ϖ f)
    (main_conjunction_third_group_holds : m + k = r) {Z : product_finite_type → Fin (m + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    cone_pairing_sum p n (shifted_threshold_coefficient r m k f) (shifted_threshold_coefficient r m k f) ≤ inner_product_form (weighted_average_moment_function S n ϖ m k f Z) (cone_with_integer_shift S n (shifted_threshold_coefficient r m k f) Z 0) :=
  weight_functions_pairing.cone_volume_upper_bound S hW hp hn hϖ hf main_conjunction_third_group_holds one_point_weighted_sum_probabilistic_independence_bounds

theorem cone_volume_exact_formula (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : bounded_support_function p n ϖ f)
    {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    inner_product_form (weighted_average_moment_function S n ϖ r 0 f Z) (kernel_quotient_path_construction W Z) = 5 * r * (r + 1) * additive_combinatorics_sieve.Cone.top_val p n (of_submodule f) :=
  scalar_mul_cone_evaluation.cone_volume_exact_formula S hW hp hn hϖ hf one_point_weighted_sum_probabilistic_independence_bounds

theorem equivariance_of_truncation (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : bounded_support_function p n ϖ f) :
    Eqv (weighted_average_moment_function S n ϖ m k f) :=
  scalar_mul_cone_evaluation.equivariance_of_truncation S hW hp hn hϖ hf

theorem bounded_by_scaled_cone (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : bounded_support_function p n ϖ f) :
    approx_pair_shift_probabilistic_independence_bounds_2 0 (weighted_average_moment_function S n ϖ r 0 f) fun Z => ((10 * r : ℕ) : ℝ≥0) • kernel_quotient_path_construction W Z :=
  scalar_mul_cone_evaluation.bounded_by_scaled_cone S hW hp hn hϖ hf

theorem exact_formula (hf : bounded_support_function p n ϖ f) : cone_self_pairing_sum p n (taylor_coefficient_matrix r f) = 5 * r * (r + 1) * additive_combinatorics_sieve.Cone.top_val p n (of_submodule f) :=
  double_sum_integrability_identities.exact_formula hf

theorem truncation_coincidence_at_r (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) : sup_over_shifted_coefficients r r f i j μ = taylor_coefficient_matrix r f i j μ := by
  have hi := i.isLt
  have key : ∀ k' ∈ Finset.range (r + 1), index_shift_operator r k' (shifted_threshold_coefficient r (r - k') k' f) i j μ =
      if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then ((5 * r - k' + (r - (i : ℕ) - j) : ℕ) : ℝ≥0) else 0 := by
    intro k' hk'
    rw [Finset.mem_range] at hk'
    unfold index_shift_operator shifted_threshold_coefficient
    by_cases h1 : k' ≤ (i : ℕ)
    · rw [dif_pos ⟨h1, by omega⟩]
      simp only [h1, true_and, Fin.val_mk]
      split_ifs with h2
      · norm_cast
        omega
      · rfl
    · rw [dif_neg (by omega)]
      simp [h1]
  unfold sup_over_shifted_coefficients
  rw [Finset.sup_congr rfl key]
  by_cases hj : j < f μ
  · apply le_antisymm
    · apply Finset.sup_le
      intro k' _
      split_ifs with h
      · unfold taylor_coefficient_matrix
        rw [if_pos hj]
        exact_mod_cast (by omega)
      · exact zero_le
    · have hmem : (i : ℕ) + j + 1 - f μ ∈ Finset.range (r + 1) := by
        rw [Finset.mem_range]; omega
      refine le_trans ?_ (Finset.le_sup (f := fun k' => if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then
        ((5 * r - k' + (r - (i : ℕ) - j) : ℕ) : ℝ≥0) else 0) hmem)
      rw [if_pos ⟨by omega, by omega⟩]
      unfold taylor_coefficient_matrix
      rw [if_pos hj]
      exact_mod_cast (by omega)
  · unfold taylor_coefficient_matrix
    rw [if_neg hj]
    exact le_antisymm (Finset.sup_le fun k' _ => by rw [if_neg (by omega)]) zero_le

theorem exists_measurable_correction (hf : bounded_support_function p n ϖ f) {k : ℕ} (hk : k < r) :
    ∃ c : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, Measurable (c i)) ∧
      (∀ i j, ∀ μ ∈ open_interval_one_to_p p, index_shift_operator r (k + 1) (shifted_threshold_coefficient r (r - (k + 1)) (k + 1) f) i j μ - c i μ ≤
        sup_over_shifted_coefficients r k f i j μ - c i μ) ∧
      ∀ i j, ∀ μ ∈ open_interval_one_to_p p, min (sup_over_shifted_coefficients r k f i j μ) (c i μ) ≤
        min (index_shift_operator r (k + 1) (shifted_threshold_coefficient r (r - (k + 1)) (k + 1) f) i j μ) (c i μ) :=
  index_shift_step_bounds.exists_measurable_correction hf hk

end spectral_character_approximation.truncation_cone_approximation
