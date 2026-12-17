module

public import Proofs.sieve_weighted_measure
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.gauss_sum_bounds
public import Proofs.trunc_indicator_sum
public import Proofs.trunc_split_index_map
public import Proofs.step_function_partition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting.step_function_truncated_indicator

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem distinct_indices_unique {g : Parameters} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.pairing_map i) (hj : μ ∈ g.pairing_map j) : i = j := by
  by_contra kernel_nonzero_2
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.pairing_map a → μ ∈ g.pairing_map b → False := by
    intro a b hab ha hb
    have h1 : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.h_eta_pos_4.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.beta_pos_x.le
    simp only [Parameters.pairing_map, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases Nat.lt_or_gt_of_ne kernel_nonzero_2 with h | h
  · exact key h hi hj
  · exact key h hj hi

def step_function_def (g : Parameters) (l L m : ℕ) (hK : l + L ≤ g.K) : flat_sequence g L where
  amf_construction := fun i => if i < l + L then m else 0
  anti := by
    intro i j hij
    show (if j < l + L then m else 0) ≤ (if i < l + L then m else 0)
    by_cases h1 : i < l + L
    · rw [if_pos h1]
      split_ifs <;> omega
    · rw [if_neg h1, if_neg (by omega)]
  flat := by
    intro i hi
    show (if i < l + L then m else 0) = (if 0 < l + L then m else 0)
    rw [if_pos (by omega), if_pos (by omega)]
  zero := by
    intro i hi
    show (if i < l + L then m else 0) = 0
    rw [if_neg (by omega)]

theorem step_function_norm_bound (g : Parameters) (l L m : ℕ) (hK : l + L ≤ g.K) : (step_function_def g l L m hK).n ≤ m := by
  show (if 0 < l + L then m else 0) ≤ m
  split_ifs <;> omega

theorem step_function_pointwise_eval (g : Parameters) (l L m : ℕ) (hK : l + L ≤ g.K) (i : ℕ) :
    (step_function_def g l L m hK).min_remainder i = if i ∈ Finset.Ico l (l + L) then m else 0 := by
  show (if i < l + L then m else 0) - (if i + L < l + L then m else 0) = _
  by_cases h1 : i < l + L
  · by_cases h2 : l ≤ i
    · rw [if_pos h1, if_neg (by omega), if_pos (Finset.mem_Ico.mpr ⟨h2, h1⟩), Nat.sub_zero]
    · rw [if_pos h1, if_pos (by omega), Nat.sub_self,
        if_neg (fun h => by rw [Finset.mem_Ico] at h; omega)]
  · rw [if_neg h1, if_neg (by omega), if_neg (fun h => by rw [Finset.mem_Ico] at h; omega)]

theorem coefficient_at_index {g : Parameters} {L : ℕ} (t : flat_sequence g L) {n i₀ d : ℕ} {μ : ℝ} (hmem : μ ∈ g.pairing_map i₀)
    (hi : i₀ < n) : t.truncated_indicator_sum n d μ = if d < t.min_remainder i₀ then 1 else 0 := by
  unfold flat_sequence.truncated_indicator_sum
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.mpr hi)]
  · split_ifs
    · exact Set.indicator_of_mem hmem _
    · rfl
  · intro j _ hj
    split_ifs
    · exact Set.indicator_of_notMem (fun h' => hj (distinct_indices_unique h' hmem)) _
    · rfl

theorem coefficient_zero_outside_support {g : Parameters} {L : ℕ} (t : flat_sequence g L) {n d : ℕ} {μ : ℝ}
    (h' : ∀ i < n, μ ∉ g.pairing_map i) : t.truncated_indicator_sum n d μ = 0 := by
  unfold flat_sequence.truncated_indicator_sum
  refine Finset.sum_eq_zero fun i hi => ?_
  split_ifs
  · exact Set.indicator_of_notMem (h' i (Finset.mem_range.mp hi)) _
  · rfl

theorem existence_of_dominating_eta (hS : uniform_nonempty_property) : ∃ cF : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate cF sc g →
    ∀ (q₀ : ℕ) [NeZero q₀], q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → decreasing_truncated_sequence_prop m a → (∀ j μ, a j μ ≤ 1) → g.consistent_weighting a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.pairing_map i) →
    ∀ k : ℕ, m ≤ k → sc.Y ^ sc.n * (g.β * sc.T) ^ (cF * (sc.n + 1)) ≤ (q₀ : ℝ) ^ k →
      (q₀ : ℝ) ^ k ≤ Real.exp sc.T →
    (∀ η : ℕ → ℝ → ℝ≥0, decreasing_truncated_sequence_prop sc.n η → g.consistent_weighting η → (∀ j μ, η j μ ≤ 1) →
      Nonempty (w.field_sieve_data sc (q₀ ^ k) η)) →
    ∃ (η : ℕ → ℝ → ℝ≥0) (J' : w.field_sieve_data sc (q₀ ^ k) η), (∀ j μ, a j μ ≤ η j μ) ∧
      ∀ X : product_finite_type → ZMod (q₀ ^ k), uniform_random_variable X →
        inner_product_form (J'.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (X o).val / q₀ ^ m) ≤ 1 / sc.T := by
  obtain ⟨c, hc⟩ := additive_combinatorics_sieve.lift_fiber_construction hS (galois_number_field_property_alt hS)
  refine ⟨c, ?_⟩
  intro w sc g sieve_card_bound q₀ _ hq h_q_exists_3 l L h_lift_mem_span h_ball_bound_2 a m hm ha imaginary_part_inequality _ haw k main_conjunction_third_group_holds ideal_restriction_norm_bound bound_monotone_exponent h_move_eq_2
  have alternative_bound_from_bundle_holds : (step_function_def g l L m h_lift_mem_span).n ≤ m := step_function_norm_bound g l L m h_lift_mem_span
  have eta_eq_indicator : ((step_function_def g l L m h_lift_mem_span).trunc (step_function_def g l L m h_lift_mem_span).n).iterative_join =
      (step_function_def g l L m h_lift_mem_span).truncated_indicator_sum g.K := flat_sequence.trunc_eq_additive_combinatorics_sieve _
  have hIs : decreasing_truncated_sequence_prop sc.n ((step_function_def g l L m h_lift_mem_span).trunc (step_function_def g l L m h_lift_mem_span).n).iterative_join :=
    flat_sequence.trunc_at_n_has_bounded_support _ (alternative_bound_from_bundle_holds.trans hm)
  have h_main_implication_2 : g.consistent_weighting ((step_function_def g l L m h_lift_mem_span).trunc (step_function_def g l L m h_lift_mem_span).n).iterative_join := by
    rw [eta_eq_indicator]
    refine ⟨fun d i hi μ hμ μ' hμ' => ?_, fun d μ hμ => coefficient_zero_outside_support _ hμ⟩
    rw [coefficient_at_index _ hμ hi, coefficient_at_index _ hμ' hi]
  have hle : ∀ j μ, ((step_function_def g l L m h_lift_mem_span).trunc (step_function_def g l L m h_lift_mem_span).n).iterative_join j μ ≤ 1 := by
    intro j μ
    rw [eta_eq_indicator]
    by_cases hμ : ∃ i < g.K, μ ∈ g.pairing_map i
    · obtain ⟨i, hi, h_is_integral_8⟩ := hμ
      rw [coefficient_at_index _ h_is_integral_8 hi]
      split_ifs
      · exact le_rfl
      · exact zero_le_one
    · push_neg at hμ
      rw [coefficient_zero_outside_support _ hμ]
      exact zero_le_one
  have independent_on_Z : ∀ j μ, a j μ ≤ ((step_function_def g l L m h_lift_mem_span).trunc (step_function_def g l L m h_lift_mem_span).n).iterative_join j μ := by
    intro j μ
    by_cases h0 : a j μ = 0
    · rw [h0]; exact zero_le
    · obtain ⟨i, h_mem_filter_5, h_is_integral_8⟩ := haw j μ h0
      have hjm : j < m := by
        by_contra hj
        exact h0 (by rw [ha.2.2.2 j (not_lt.mp hj)]; rfl)
      have h_dim_extension : i < g.K := by
        have := (Finset.mem_Ico.mp h_mem_filter_5).2
        omega
      rw [eta_eq_indicator, coefficient_at_index _ h_is_integral_8 h_dim_extension, step_function_pointwise_eval, if_pos h_mem_filter_5, if_pos hjm]
      exact imaginary_part_inequality j μ
  obtain ⟨J⟩ := h_move_eq_2 _ hIs h_main_implication_2 hle
  refine ⟨_, J, independent_on_Z, fun X hX => ?_⟩
  exact hc w sc g sieve_card_bound ⟨q₀, hq⟩ h_q_exists_3 L (step_function_def g l L m h_lift_mem_span) (alternative_bound_from_bundle_holds.trans hm) h_ball_bound_2 k m alternative_bound_from_bundle_holds main_conjunction_third_group_holds ideal_restriction_norm_bound bound_monotone_exponent J X hX

end spectral_character_approximation.jacobian_chart_compatibility_lifting.step_function_truncated_indicator
